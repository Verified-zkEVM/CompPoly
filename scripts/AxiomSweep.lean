/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
import Lean

/-!
# Axiom sweep: whole-library kernel-level axiom and `sorry` accounting

Walks the compiled environment and computes, for every declaration in `CompPoly.*` and
`CompPolyTests.*` modules, the set of axioms its statement and proof ultimately
depend on — the same information as `#print axioms`, for the whole library at once.

Because this reads elaborated `.olean` data rather than source text, it sees exactly what
was added to the environment: private declarations and instances are reported, compiler-generated
auxiliaries are traversed (their taint surfaces on the parent declaration), and no
source-level heuristics are involved. The sweep covers what the root modules transitively
import — pair it with the repo's import-completeness gate so every
source file is actually in scope; an unimported file is invisible to any kernel-level
census.

Known blind spots, shared with `#print axioms` (all environment-walking tools):
* structure-field **default values** and autoparams (`:= by sorry`) are re-elaborated at
  each use site and attach to no swept constant of the defining module;
* `example`s never enter the environment;
* files not transitively imported by the swept roots are invisible (pair with the repo's
  import-completeness gate);
* a declaration added without kernel checking (`set_option debug.skipKernelTC true`, or
  meta code calling `addDeclWithoutChecking`) is reported with whatever axioms its term
  mentions, even if the kernel would reject it.
CI covers the first two with a blocking `lake build --wfail` over the library and the
tests, which fails on every `sorry` warning, and the last with
`lake exe kernelreplay` (`scripts/KernelReplay.lean`), which re-checks every module in the kernel.

Modes (run after `lake build` and `lake test`, which build both roots):

```
lake exe axiomsweep                     # summary only
lake exe axiomsweep --out report.json   # also write the full per-declaration report
lake exe axiomsweep --check             # gate against scripts/axiom_baseline.json
lake exe axiomsweep --update-baseline   # rewrite the baseline from the current build
lake exe axiomsweep --statements s.json # also write statement digests (see below)
```

The committed baseline (`scripts/axiom_baseline.json`) records the currently-known
`sorryAx`-tainted declarations and any declarations depending on non-standard axioms
(anything beyond `propext`, `Classical.choice`, `Quot.sound`). Native trust is never
baselineable: bare `Lean.ofReduceBool` / `Lean.trustCompiler` dependencies and generated
`…._native.<tactic>.ax_*` axioms both make `--check` fail and prevent
`--update-baseline`. Other native axiom names are normalized under their owning
declaration so diagnostics remain stable across rebuilds. `--check` fails exactly when
a declaration is tainted that the baseline does not cover. When gaps are closed,
`--check` reports them and stays green; run `--update-baseline` to shrink the file in the
same PR.

Exit codes, which CI's `trusted-gates` job reads to decide whether a code owner may sign
off:

* `0`: no new taint (`--check`), or the requested output was written;
* `2`: bad arguments, or the roots or the baseline could not be read;
* `3`: `--check` found new `sorry` or non-standard-axiom taint that the baseline does not
  cover, and nothing worse. A code owner's sign-off can accept this;
* `4`: native-compiler trust (`--check` or `--update-baseline`), which nothing can accept.

The script itself never returns `1`. `lean --run` returns `1` when the script fails to
compile or throws an exception. A status of `1` therefore means that the sweep reached no
verdict.
-/

open Lean

namespace AxiomSweep

/-- Exit code: new `sorry` or non-standard-axiom taint, and no native-compiler trust. -/
def exitNewTaint : UInt32 := 3

/-- Exit code: native-compiler trust, which no baseline or sign-off can accept. -/
def exitNativeTrust : UInt32 := 4

/-- Root modules swept when no `--root` is given. -/
def defaultRoots : Array Name := #[`CompPoly, `CompPolyTests]

/-- Axioms that carry no extra trust assumptions beyond Lean's standard foundation. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Axioms that may never be baselined: bare or generated native-compiler trust.
A baseline edit cannot green these — remove the dependency instead. (Zero hits today;
this floor keeps the baseline from ever becoming a second, laxer policy.) -/
def neverAllowlistable (a : String) : Bool :=
  a == "Lean.ofReduceBool" || a == "Lean.trustCompiler" ||
    (a.splitOn "._native.").length != 1

/-- Phase 1: DFS. Compute, for every constant reachable from the work list, an
under-approximation of the set of axioms it transitively depends on, memoised across
roots via `memo`. Also records the finalisation order — a topological order of the
dependency graph except inside mutual-inductive cycles.

`gray` marks constants whose dependencies are still being expanded. Back-edges (cycles,
which the kernel only permits inside mutual inductive families) contribute nothing in
this phase; `repair` below propagates to the true fixpoint. An axiom contributes itself
plus anything reachable through its *type* (matching Lean's own `CollectAxioms`). -/
partial def collect (env : Environment) (stack : List Name) (gray : Std.HashSet Name)
    (memo : Std.HashMap Name (Array Name)) (order : Array Name) :
    Std.HashMap Name (Array Name) × Array Name :=
  match stack with
  | [] => (memo, order)
  | n :: rest =>
    if memo.contains n then
      collect env rest gray memo order
    else match env.find? n with
      | none => collect env rest gray (memo.insert n #[]) order
      | some ci =>
        let deps := ci.getUsedConstantsAsSet.toList
        if gray.contains n then
          let seed : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
          let axs := deps.foldl (init := seed) fun acc d =>
            match memo[d]? with
            | some as => as.foldl (init := acc) fun acc a =>
                if acc.contains a then acc else acc.push a
            | none => acc
          collect env rest gray (memo.insert n axs) (order.push n)
        else
          let pending := deps.filter fun d => !memo.contains d && !gray.contains d
          collect env (pending ++ stack) (gray.insert n) memo order

/-- Phase 2: propagate to fixpoint. The DFS under-approximates inside mutual-inductive
cycles (a member's taint may not reach its siblings), and — because `memo` persists
across roots — anything finalised after reading such a member inherits the error.
Re-deriving every set in finalisation order until nothing changes computes the least
fixpoint of the closure equations: the true kernel-level axiom dependency set. This is
strictly more accurate than `#print axioms`, whose `CollectAxioms` has the same
mutual-family blind spot this phase repairs. Sets grow monotonically and are bounded,
so termination is immediate; in practice one or two passes suffice. -/
partial def repair (env : Environment) (order : Array Name)
    (memo : Std.HashMap Name (Array Name)) : Std.HashMap Name (Array Name) :=
  let (memo', changed) := order.foldl (init := (memo, false)) fun (memo, changed) n =>
    match env.find? n with
    | none => (memo, changed)
    | some ci =>
      let deps := ci.getUsedConstantsAsSet.toList
      let seed : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
      let axs := deps.foldl (init := seed) fun acc d =>
        match memo[d]? with
        | some as => as.foldl (init := acc) fun acc a =>
            if acc.contains a then acc else acc.push a
        | none => acc
      let old := (memo[n]?.getD #[]).size
      if axs.size == old then (memo, changed)
      else (memo.insert n axs, true)
  if changed then repair env order memo' else memo'

/-- One row of the per-declaration report. -/
structure Entry where
  name : String
  module : String
  kind : String
  line : Option Nat
  axioms : Array String
  deriving ToJson

/-- A declaration depending on axioms beyond the standard foundation (and `sorryAx`,
which is tracked separately). -/
structure NonstandardEntry where
  name : String
  axioms : Array String
  deriving FromJson, ToJson

/-- The committed regression baseline. -/
structure Baseline where
  «sorry» : Array String
  nonstandard : Array NonstandardEntry
  deriving FromJson, ToJson

/-- Collapse the volatile counter suffix of native trust axioms
(`Foo._native.native_decide.ax_1_1` → `Foo._native.native_decide`), so baselines key by
owning declaration rather than a rebuild-volatile counter. -/
def normalizeAxiomName (s : String) : String :=
  match s.splitOn "._native." with
  | [owner, tail] =>
    match tail.splitOn "." with
    | tactic :: _ => owner ++ "._native." ++ tactic
    | _ => s
  | _ => s

/-- Sort and deduplicate (normalisation can identify adjacent names). -/
def dedupSort (a : Array String) : Array String :=
  (a.qsort (· < ·)).foldl (init := #[]) fun acc x =>
    if acc.back? == some x then acc else acc.push x

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- Whether to report a constant: skip compiler-internal auxiliaries (`_proof_*`,
`match_*`, numbered equation lemmas, …), whose axiom footprint is inherited by their
parent declaration, but keep `private` declarations (checked under their user-facing
name, since the `_private` mangling would otherwise look internal). On-demand aux
lemmas with symbolic names (`.eq_def`, `.congr_simp`) are reported. -/
def isReportable (n : Name) : Bool :=
  !n.hasMacroScopes && !((privateToUserName? n).getD n).isInternalDetail

/-- Enumerate the reportable declarations of every module under one of `roots` and
compute their axiom closures. -/
def sweptTargets (env : Environment) (roots : Array Name) : Array (Name × Name) × Nat := Id.run do
  let mut targets : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut moduleCount := 0
  for (mname, mdata) in env.header.moduleNames.zip env.header.moduleData do
    if roots.any (·.isPrefixOf mname) then
      moduleCount := moduleCount + 1
      for c in mdata.constNames do
        -- A realised constant (e.g. `.congr_simp`) can appear in several modules'
        -- `constNames`; report it once, under the first module that carries it.
        if isReportable c && !seen.contains c then
          seen := seen.insert c
          targets := targets.push (c, mname)
  return (targets, moduleCount)

def buildEntries (roots : Array Name) : CoreM (Array Entry × Nat) := do
  let env ← getEnv
  let (targets, moduleCount) := sweptTargets env roots
  let (memo0, order) :=
    targets.foldl (init := (({} : Std.HashMap Name (Array Name)), (#[] : Array Name)))
      fun (memo, order) (c, _) => collect env [c] {} memo order
  let memo := repair env order memo0
  let mut entries : Array Entry := #[]
  for (c, mname) in targets do
    let some ci := env.find? c | continue
    let line := (← findDeclarationRanges? c).map (·.range.pos.line)
    entries := entries.push {
      name := c.toString
      module := mname.toString
      kind := kindOf ci
      line := line
      axioms := dedupSort ((memo[c]?.getD #[]).map (normalizeAxiomName ·.toString)) }
  return (entries.qsort (fun a b => a.name < b.name), moduleCount)

/-! ## Statement export

`--statements FILE` writes, for every reportable declaration, a digest of its statement and,
for anything but a theorem, of its value. CI diffs the export of a pull request against the
export of its base revision and reports which statements changed. The digests fold in the
digests of every internal constant they mention (`match_1`, `_proof_1`, …), so a change
hidden in such an auxiliary still changes the digest of the declaration that uses it.
Private declarations are reportable and get their own entries. -/

/-- One row of the statement export. Digests are decimal `UInt64`s. -/
structure StatementEntry where
  name : String
  module : String
  kind : String
  levelParams : Array String
  type : String
  value : Option String
  deriving ToJson

abbrev DigestM := StateM (Std.HashMap Name UInt64)

/-- The binder info of each argument in the leading `∀` telescope, so that an argument turning
implicit or explicit changes a statement's digest. -/
def telescopeBinderInfos : Expr → List BinderInfo
  | .forallE _ _ b bi => bi :: telescopeBinderInfos b
  | .mdata _ e => telescopeBinderInfos e
  | _ => []

mutual
/-- Digest of an expression: Lean's structural hash, which ignores binder names (hygienic
names such as `inst✝` carry counters that move whenever earlier code in the file changes),
mixed with the binder infos of the leading telescope and the full digest of each internal
constant it mentions. -/
partial def exprDigest (env : Environment) (gray : List Name) (e : Expr) : DigestM UInt64 := do
  let mut h := mixHash e.hash (hash (repr (telescopeBinderInfos e)).pretty)
  for d in e.getUsedConstants do
    unless isReportable d do
      h := mixHash h (← fullDigest env gray d)
  return h

/-- Memoised digest of a whole internal constant: kind, universe parameters in order, type,
and value unless it is a theorem. `gray` cuts cycles through mutual auxiliaries. -/
partial def fullDigest (env : Environment) (gray : List Name) (n : Name) : DigestM UInt64 := do
  if let some d := (← get)[n]? then return d
  if gray.contains n then return 0
  let some ci := env.find? n | return 0
  let t ← exprDigest env (n :: gray) ci.type
  let v ← match ci with
    | .thmInfo _ => pure 0
    | _ => match ci.value? (allowOpaque := true) with
      | some v => exprDigest env (n :: gray) v
      | none => pure 0
  let d := mixHash (mixHash (hash (kindOf ci)) (hash ci.levelParams.toString)) (mixHash t v)
  modify (·.insert n d)
  return d
end

/-- The statement export of every reportable declaration under `roots`. -/
def buildStatements (env : Environment) (roots : Array Name) : Array StatementEntry := Id.run do
  let (targets, _) := sweptTargets env roots
  let mut memo : Std.HashMap Name UInt64 := {}
  let mut out : Array StatementEntry := #[]
  for (c, mname) in targets do
    let some ci := env.find? c | continue
    let ((t, v), memo') := (do
      let t ← exprDigest env [c] ci.type
      let v ← match ci with
        | .thmInfo _ => pure none
        | _ => match ci.value? (allowOpaque := true) with
          | some v => some <$> exprDigest env [c] v
          | none => pure none
      return (t, v) : DigestM _).run memo
    memo := memo'
    out := out.push {
      name := c.toString
      module := mname.toString
      kind := kindOf ci
      levelParams := ci.levelParams.toArray.map (·.toString)
      type := toString t
      value := v.map toString }
  return out.qsort (fun a b => a.name < b.name)

def isStandard (a : String) : Bool :=
  standardAxioms.any (toString · == a)

def sorryAxName : String := "sorryAx"

/-- Non-standard axioms of an entry: everything beyond the standard foundation, with
`sorryAx` tracked separately. -/
def nonstandardOf (e : Entry) : Array String :=
  e.axioms.filter fun a => !isStandard a && a != sorryAxName

/-- Project the current build's taint sets into baseline form (deterministically
sorted, since `entries` is sorted by name). -/
def currentBaseline (entries : Array Entry) : Baseline where
  «sorry» := (entries.filter (·.axioms.contains sorryAxName)).map (·.name)
  nonstandard := entries.filterMap fun e =>
    let bad := nonstandardOf e
    if bad.isEmpty then none else some { name := e.name, axioms := bad }

/-- Report native-compiler trust that repository policy forbids baselining. Returns
whether any forbidden dependency was found. -/
def reportNeverAllowlistable (cur : Baseline) : IO Bool := do
  let floor := cur.nonstandard.filter fun e => e.axioms.any neverAllowlistable
  if floor.isEmpty then
    return false
  IO.eprintln s!"axiomsweep: {floor.size} declaration(s) depend on never-allowlistable \
    axioms (native-compiler trust) — remove the dependency instead:"
  for e in floor do
    IO.eprintln s!"  {e.name} : {e.axioms.filter neverAllowlistable}"
  return true

/-- Compare the current taint sets against the committed baseline. Returns the exit
code: `exitNativeTrust` if anything depends on native-compiler trust, else `exitNewTaint`
if there is new taint the baseline does not cover, else `0`. -/
def runCheck (cur : Baseline) (basePath : String) : IO UInt32 := do
  if !(← System.FilePath.pathExists basePath) then
    IO.eprintln s!"axiomsweep: baseline {basePath} not found; \
      create it with `lake exe axiomsweep --update-baseline`"
    return 2
  let base ← match Json.parse (← IO.FS.readFile basePath) >>= fromJson? (α := Baseline) with
    | .ok b => pure b
    | .error e =>
      IO.eprintln s!"axiomsweep: cannot parse baseline {basePath}: {e}"
      return 2
  let newSorry := cur.«sorry».filter (!base.«sorry».contains ·)
  let fixedSorry := base.«sorry».filter (!cur.«sorry».contains ·)
  let newNonstd := cur.nonstandard.filter fun e =>
    match base.nonstandard.find? (·.name == e.name) with
    | none => true
    | some b => e.axioms.any (!b.axioms.contains ·)
  let fixedNonstd := base.nonstandard.filter fun b =>
    match cur.nonstandard.find? (·.name == b.name) with
    | none => true
    | some c => b.axioms.any (!c.axioms.contains ·)
  let native ← reportNeverAllowlistable cur
  let mut failed := false
  if !newSorry.isEmpty then
    failed := true
    IO.eprintln s!"axiomsweep: {newSorry.size} declaration(s) newly depend on sorryAx \
      (not in {basePath}):"
    for n in newSorry do IO.eprintln s!"  {n}"
  if !newNonstd.isEmpty then
    failed := true
    IO.eprintln s!"axiomsweep: {newNonstd.size} declaration(s) newly depend on \
      non-standard axioms (not in {basePath}):"
    for e in newNonstd do IO.eprintln s!"  {e.name} : {e.axioms}"
  if native then
    return exitNativeTrust
  if failed then
    IO.eprintln s!"axiomsweep: if intentional (new tagged sorry), refresh the baseline \
      with `lake exe axiomsweep --update-baseline` and commit the diff."
    return exitNewTaint
  if !fixedSorry.isEmpty || !fixedNonstd.isEmpty then
    IO.println s!"axiomsweep: good news — {fixedSorry.size + fixedNonstd.size} baseline \
      entr(y/ies) no longer tainted; run `lake exe axiomsweep --update-baseline` to shrink \
      the baseline:"
    for n in fixedSorry do IO.println s!"  {n}"
    for e in fixedNonstd do IO.println s!"  {e.name}"
  IO.println "axiomsweep: check passed (no new axiom/sorry taint)."
  return 0

structure Config where
  roots : Array Name := #[]
  out? : Option String := none
  statements? : Option String := none
  check : Bool := false
  update : Bool := false
  baseline : String := "scripts/axiom_baseline.json"

def parseArgs : List String → Config → Except String Config
  | [], cfg => .ok cfg
  | "--check" :: rest, cfg => parseArgs rest { cfg with check := true }
  | "--update-baseline" :: rest, cfg => parseArgs rest { cfg with update := true }
  | "--out" :: path :: rest, cfg => parseArgs rest { cfg with out? := some path }
  | "--statements" :: path :: rest, cfg => parseArgs rest { cfg with statements? := some path }
  | "--baseline" :: path :: rest, cfg => parseArgs rest { cfg with baseline := path }
  | "--root" :: mod :: rest, cfg =>
    parseArgs rest { cfg with roots := cfg.roots.push mod.toName }
  | arg :: _, _ => .error s!"axiomsweep: unknown or incomplete argument: {arg}\n\
      usage: lake exe axiomsweep [--out FILE] [--statements FILE] [--check] \
      [--update-baseline] [--baseline FILE] [--root MOD]*\n      \
      (--check and --update-baseline are mutually exclusive)"

end AxiomSweep

open AxiomSweep in
unsafe def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args {} with
    | .ok cfg => pure cfg
    | .error e => IO.eprintln e; return 2
  if cfg.check && cfg.update then
    IO.eprintln "axiomsweep: --check and --update-baseline are mutually exclusive"
    return 2
  let roots := if cfg.roots.isEmpty then defaultRoots else cfg.roots
  initSearchPath (← findSysroot)
  -- Initializers are left disabled: an `initialize` block in the swept code would otherwise
  -- run inside this process, before the baseline is read, and could change the verdict.
  -- Reading constants and declaration ranges needs no initializer.
  let env ← try
      importModules (roots.map ({ module := · })) {} (trustLevel := 1024)
        (loadExts := false)
    catch e =>
      IO.eprintln s!"axiomsweep: cannot import root modules {roots}: {e.toString}\n\
        (build them first with `lake build` and `lake test`; roots must be importable \
        modules — glob-based libs without an umbrella module cannot be swept by library \
        name)"
      return (2 : UInt32)
  let ((entries, moduleCount), _) ← (buildEntries roots).toIO
    { fileName := "<axiomsweep>", fileMap := default } { env }
  let cur := currentBaseline entries
  let distinctNonstd := cur.nonstandard.foldl (init := (#[] : Array String)) fun acc e =>
    e.axioms.foldl (init := acc) fun acc a => if acc.contains a then acc else acc.push a
  IO.println s!"axiomsweep: {entries.size} declarations across {moduleCount} modules \
    under {roots}"
  IO.println s!"  sorryAx-tainted: {cur.«sorry».size}"
  IO.println s!"  non-standard-axiom-tainted: {cur.nonstandard.size} \
    (axioms: {distinctNonstd})"
  if let some path := cfg.statements? then
    let report := Json.mkObj [
      ("toolchain", toJson Lean.versionString),
      ("roots", toJson (roots.map (·.toString))),
      ("declarations", toJson (buildStatements env roots))]
    IO.FS.writeFile path (report.compress ++ "\n")
    IO.println s!"axiomsweep: wrote statement export to {path}"
  if let some out := cfg.out? then
    let report := Json.mkObj [
      ("roots", toJson (roots.map (·.toString))),
      ("declarationCount", toJson entries.size),
      ("declarations", toJson entries)]
    IO.FS.writeFile out (report.pretty ++ "\n")
    IO.println s!"axiomsweep: wrote report to {out}"
  if cfg.update then
    if ← reportNeverAllowlistable cur then
      IO.eprintln "axiomsweep: refusing to write a baseline containing native trust."
      return exitNativeTrust
    IO.FS.writeFile cfg.baseline ((toJson cur).pretty ++ "\n")
    IO.println s!"axiomsweep: wrote baseline to {cfg.baseline}"
    return 0
  if cfg.check then
    return (← runCheck cur cfg.baseline)
  return 0
