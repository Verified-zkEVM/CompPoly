#!/usr/bin/env -S uv run --no-project --python 3.12 python
"""Generate the cofactors that `CompPoly.RabinCert.BinarySparse.check` needs.

The generator is outside the trusted code base. The Lean kernel re-checks every cofactor.

Usage:

    uv run --no-project --python 3.12 python scripts/gen_rabin_certificate_binary_sparse.py N E1 E2 ...
    uv run --no-project --python 3.12 python scripts/gen_rabin_certificate_binary_sparse.py --self-test

The modulus is `f = z^N + z^E1 + z^E2 + ...` over `F_2`. The script checks in Python that
`z^(2^N) = z` modulo `f`. For each prime `l` dividing `N`, it computes `c` with
`c * (z^(2^(N/l)) + z) = 1` modulo `f` and checks that product. It then prints the Lean
declaration `certs : List (ℕ × ℕ)`, in which each entry is `(N / l, c)`. The exit code is
non-zero if `f` fails a condition of Rabin's test, in which case `f` is reducible or outside
the limits of the Lean checker (`N ≤ 1024` and `2 * E ≤ N`).

A polynomial over `F_2` is an integer whose bit `i` is the coefficient of `z^i`.
"""
import argparse
import itertools
import sys

MAX_DEGREE = 1024
LIMB_BITS = 256
LINE_LIMIT = 100


def deg(a):
    return a.bit_length() - 1


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def pdivmod(a, b):
    q = 0
    db = deg(b)
    while a and deg(a) >= db:
        s = deg(a) - db
        q ^= 1 << s
        a ^= b << s
    return q, a


def pmod(a, f):
    return pdivmod(a, f)[1]


def inverse(g, f):
    """Extended Euclid: `u` with `g * u = 1` modulo `f`, or `None` if `gcd(g, f) != 1`."""
    r0, r1 = f, g
    s0, s1 = 0, 1
    while r1:
        q, r = pdivmod(r0, r1)
        r0, r1 = r1, r
        s0, s1 = s1, s0 ^ pmul(q, s1)
    if r0 != 1:
        return None
    return pmod(s0, f)


def z_pow_two_pow(m, f):
    """`z^(2^m)` modulo `f`, by `m` squarings."""
    r = 2
    for _ in range(m):
        r = pmod(pmul(r, r), f)
    return r


def prime_factors(n):
    ps, p = [], 2
    while p * p <= n:
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ps.append(n)
    return ps


def modulus(n, es):
    f = 1 << n
    for e in es:
        f ^= 1 << e
    return f


def cofactors(n, es):
    """The pairs `(n / l, c)` for the primes `l` dividing `n`. Raises `ValueError` if a
    condition of the Lean checker or of Rabin's test fails."""
    if not 2 <= n <= MAX_DEGREE:
        raise ValueError(f"degree {n} is outside 2..{MAX_DEGREE}")
    if any(e < 0 or 2 * e > n for e in es):
        raise ValueError(f"an exponent violates 2 * e <= {n}")
    if len(set(es)) != len(es) or n in es:
        raise ValueError("exponents must be distinct and below the degree")
    f = modulus(n, es)
    if z_pow_two_pow(n, f) != 2:
        raise ValueError("z^(2^n) != z modulo f")
    out = []
    for p in prime_factors(n):
        g = z_pow_two_pow(n // p, f) ^ 2
        u = inverse(g, f)
        if u is None:
            raise ValueError(f"gcd(f, z^(2^(n/{p})) + z) != 1")
        assert pmod(pmul(g, u), f) == 1
        out.append((n // p, u))
    return out


def lean_nat(c):
    """A Lean expression for `c` whose lines stay below `LINE_LIMIT` characters."""
    if len(f"  (0000, 0x{c:x}),") < LINE_LIMIT:
        return [f"0x{c:x}"]
    limbs = []
    while c:
        limbs.append(c & ((1 << LIMB_BITS) - 1))
        c >>= LIMB_BITS
    width = LIMB_BITS // 4
    return [f"0x{l:0{width}x}" + (f" <<< {LIMB_BITS * i}" if i else "")
            for i, l in enumerate(limbs)]


def to_lean(certs, name="certs"):
    lines = [f"def {name} : List (ℕ × ℕ) := ["]
    for m, c in certs:
        parts = lean_nat(c)
        if len(parts) == 1:
            lines.append(f"  ({m}, {parts[0]}),")
        else:
            lines.append(f"  ({m},")
            lines += [f"    {p} +" for p in parts[:-1]] + [f"    {parts[-1]}),"]
    lines.append("]")
    return "\n".join(lines)


def is_irreducible_brute_force(f):
    """Trial division by every polynomial of degree at most `deg(f) / 2`."""
    return all(pmod(f, d) for d in range(2, 1 << (deg(f) // 2 + 1)))


def self_test():
    failures = []

    def expect(name, ok):
        if not ok:
            failures.append(name)

    # GHASH: z^128 + z^7 + z^2 + z + 1. Its only prime divisor is 2, so one cofactor.
    ghash = cofactors(128, [0, 1, 2, 7])
    expect("ghash has one cofactor", [m for m, _ in ghash] == [64])
    f = modulus(128, [0, 1, 2, 7])
    expect("ghash cofactor inverts", pmod(pmul(ghash[0][1], z_pow_two_pow(64, f) ^ 2), f) == 1)
    # Degree 192 = 2^6 * 3 needs the cofactors for 96 and 64.
    expect("192 needs two cofactors", [m for m, _ in cofactors(192, [0, 1, 2, 7])] == [96, 64])
    # A prime degree needs only the cofactor for 1.
    expect("prime degree", [m for m, _ in cofactors(571, [0, 2, 5, 10])] == [1])
    # Reducible: z^8 + z^4 = z^4 (z + 1)^4 and the product (z + 1) z (z^2 + z + 1) (z^4 + z + 1).
    reducible = pmul(pmul(0b11, 0b10), pmul(0b111, 0b10011))
    expect("reducible example has degree 8", deg(reducible) == 8)
    expect("reducible example is rejected",
           raises(lambda: cofactors(8, [e for e in range(8) if reducible >> e & 1])))
    # Outside the limits: 2 * e > n, n > 1024.
    expect("2e > n is rejected", raises(lambda: cofactors(8, [0, 5])))
    expect("n > 1024 is rejected", raises(lambda: cofactors(1025, [0])))
    # Agreement with trial division, over every modulus within the limits for n <= 12.
    for n in range(2, 13):
        for k in range(n // 2 + 1):
            for es in itertools.combinations(range(n // 2 + 1), k):
                if 0 not in es:
                    continue
                try:
                    cofactors(n, list(es))
                    accepted = True
                except ValueError:
                    accepted = False
                expect(f"n={n} es={es} agrees with trial division",
                       accepted == is_irreducible_brute_force(modulus(n, list(es))))
    # The emitted Lean fits the line limit even for a 768-bit cofactor.
    text = to_lean(cofactors(768, [0, 4, 17, 19]))
    expect("lean lines fit", all(len(line) <= LINE_LIMIT for line in text.splitlines()))
    for failure in failures:
        print("FAIL:", failure, file=sys.stderr)
    print("self-test:", "FAILED" if failures else "ok")
    return 1 if failures else 0


def raises(thunk):
    try:
        thunk()
    except ValueError:
        return True
    return False


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("n", type=int, nargs="?", help="degree of the modulus")
    ap.add_argument("es", type=int, nargs="*", help="exponents of the low terms")
    ap.add_argument("--name", default="certs", help="name of the emitted Lean declaration")
    ap.add_argument("--self-test", action="store_true", help="run the known-answer tests")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if args.n is None:
        ap.error("give n and the exponents, or --self-test")
    try:
        certs = cofactors(args.n, args.es)
    except ValueError as err:
        print(f"error: {err}", file=sys.stderr)
        return 1
    print(to_lean(certs, args.name))
    return 0


if __name__ == "__main__":
    sys.exit(main())
