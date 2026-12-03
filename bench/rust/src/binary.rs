//! Binary fields: Fan–Paar tower coefficients, matching CompPoly's ConcreteBinaryTower basis
//! (Binius), and the GHASH polynomial basis, matching CompPoly's BF128Ghash (Binius64).
use crate::{
    harness::{latency, measure, throughput_pair, BenchValue, DIGEST_MODULUS},
    Fixture,
};
use binius64_field::{
    arithmetic_traits::{InvertOrZero as _, Square as _},
    Ghash128b,
};
use binius_field::{
    arithmetic_traits::{InvertOrZero as _, Square as _},
    BinaryField128b, BinaryField64b, BinaryField8b,
};
use std::hint::black_box;

macro_rules! value {
    ($field:ty, $word:expr) => {
        impl BenchValue for $field {
            fn checksum(self) -> u128 {
                // Reduce the complete coordinate word, including both 128-bit limbs.
                $word(self) % DIGEST_MODULUS
            }
            fn sink(self) -> u64 {
                let word = $word(self);
                word as u64 ^ (word >> 64) as u64
            }
        }
    };
}
value!(BinaryField8b, |x: BinaryField8b| x.val() as u128);
value!(BinaryField64b, |x: BinaryField64b| x.val() as u128);
value!(BinaryField128b, |x: BinaryField128b| x.val());
value!(Ghash128b, u128::from);

#[inline(always)]
fn square_chain<F: Copy>(square: impl Fn(F) -> F + Copy, mut x: F) -> F {
    for _ in 0..9 {
        x = square(square(square(square(square(square(square(x)))))));
    }
    x
}

/// One field's operations, passed as known functions so every chain inlines them.
#[inline(always)]
fn run_field<F: BenchValue + Copy>(
    fixture: &Fixture,
    validate_only: bool,
    xs: Vec<F>,
    add: impl Fn(F, F) -> F + Copy,
    mul: impl Fn(F, F) -> F + Copy,
    square: impl Fn(F) -> F + Copy,
    inv: impl Fn(F) -> F + Copy,
) {
    let constant = black_box(xs[0]);
    match fixture.operation.as_str() {
        "mul" => {
            measure(fixture, "latency", 64, validate_only, |i| {
                latency(|x| mul(x, constant), 64, xs[i % 64])
            });
            measure(fixture, "throughput", 64, validate_only, |i| {
                throughput_pair(mul, constant, 32, xs[i % 64], xs[(i + 1) % 64])
            });
        }
        "square" => measure(fixture, "latency", 63, validate_only, |i| {
            square_chain(square, xs[i % 64])
        }),
        "inv" => measure(fixture, "latency", 64, validate_only, |i| {
            latency(|x| inv(add(x, constant)), 64, xs[i % 64])
        }),
        _ => panic!("unsupported binary operation"),
    }
}

macro_rules! run_binius {
    ($fixture:expr, $validate_only:expr, $words:expr, $field:ident, $word:ty) => {
        run_field(
            $fixture,
            $validate_only,
            $words
                .into_iter()
                .map(|x| $field::new(x as $word))
                .collect(),
            |a, b| a + b,
            |a, b| a * b,
            |x: $field| x.square(),
            |x: $field| x.invert_or_zero(),
        )
    };
}

pub fn run(fixture: &Fixture, validate_only: bool) {
    let (bits, basis) = match fixture.field.as_str() {
        "tower-bt8" => (8, "fan-paar-tower"),
        "tower-bt64" => (64, "fan-paar-tower"),
        "tower-bt128" => (128, "fan-paar-tower"),
        "ghash-bf128" => (128, "ghash-polynomial"),
        _ => panic!("unsupported binary field"),
    };
    assert_eq!(fixture.encoding, "field-coordinates-le-v1");
    assert_eq!(fixture.basis, basis);
    assert!(fixture.modulus.is_empty());
    assert_eq!(
        fixture.group_key,
        format!("fields-{}-{}", fixture.field, fixture.operation)
    );
    assert_eq!(fixture.inputs.len(), 64);
    assert_eq!(fixture.exponent, 0);
    assert_eq!(fixture.throughput_rounds, 32);
    assert_eq!(
        fixture.latency_rounds,
        if fixture.operation == "square" {
            63
        } else {
            64
        }
    );
    let words: Vec<u128> = fixture
        .inputs
        .iter()
        .map(|bytes| {
            assert_eq!(bytes.len(), bits / 8);
            let mut word = [0; 16];
            word[..bytes.len()].copy_from_slice(bytes);
            let word = u128::from_le_bytes(word);
            assert!(word >= 2, "trivial multiplication input");
            word
        })
        .collect();
    match fixture.field.as_str() {
        "tower-bt8" => run_binius!(fixture, validate_only, words, BinaryField8b, u8),
        "tower-bt64" => run_binius!(fixture, validate_only, words, BinaryField64b, u64),
        "tower-bt128" => run_binius!(fixture, validate_only, words, BinaryField128b, u128),
        "ghash-bf128" => run_binius!(fixture, validate_only, words, Ghash128b, u128),
        _ => unreachable!(),
    }
}
