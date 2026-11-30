/-
Copyright (c) 2026 CompPoly Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Valerii Huhnin
-/
module

public import CompPolyBench.Common
public import CompPoly.Multilinear.ArrayKernels
public import CompPoly.Multilinear.Basic
public import CompPoly.Multilinear.ManyEval

/-!
# Multilinear Benchmarks
-/

public section

open CompPoly

namespace CompPolyBench

/-- Number of multilinear polynomials used by many-MLE benchmarks. -/
private def manyMlePolyCount : Nat := 256

/-- Number of distinct evaluation points cycled by the single-polynomial groups.

Also the period of their bodies in the iteration index, and so their digest
length. -/
private def multilinearPointCount : Nat := 32

/-- Number of variables used by many-MLE benchmarks. -/
private def manyMleVarCount : Nat := 12

/-- Number of hypercube values per polynomial in many-MLE benchmarks. -/
private def manyMleHypercubeSize : Nat := 2 ^ manyMleVarCount

/-- Input-shape label for many multilinear evaluations at one shared point. -/
private def manyMleShape : String :=
  s!"{manyMlePolyCount} hypercube tables, {manyMleVarCount} vars, " ++
    s!"{manyMleHypercubeSize} values each, one shared point"

/-- Group key for the KoalaBear many-MLE benchmark configuration. -/
private def manyMleKoalaBearGroupKey : String :=
  "multilinear-many-mle-koalabear"

/-- Report title for the KoalaBear many-MLE benchmark configuration. -/
private def manyMleKoalaBearTitle : String :=
  "Multilinear many-polynomial one-point evaluation (KoalaBear)"

/-- Build hypercube-form multilinear polynomials from one flat value array. -/
private def mlePolysOfFlatArray {R : Type*} [Zero R] (polyCount n : Nat) (values : Array R) :
    Array (CMlPolynomialEval R n) := Id.run do
  let cubeCount := 2 ^ n
  let mut polys := #[]
  for polyIdx in [0:polyCount] do
    let mut polyValues := #[]
    for cubeIdx in [0:cubeCount] do
      polyValues := polyValues.push (values.getD (polyIdx * cubeCount + cubeIdx) 0)
    polys := polys.push (CMlPolynomialEval.ofArray polyValues n)
  return polys

/-- Run KoalaBear coefficient-form multilinear evaluation benchmarks. -/
private def runKoalaBearMultilinearCoeff (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (coeffs, gen) := (koalaBearVector 256 false).run gen
  let (points, gen) := (koalaBearPoints 256).run gen
  let coeffPoly : CMlPolynomial KoalaBear.Field 8 := CMlPolynomial.ofArray coeffs 8
  let evalPoint (i : Nat) : Vector KoalaBear.Field 8 :=
    Vector.ofFn fun j ↦ points.getD ((i % multilinearPointCount + j.val) % points.size) 0
  let fastCoeffs := koalaBearFastArray coeffs
  let fastPoints := koalaBearFastArray points
  let fastCoeffPoly : CMlPolynomial KoalaBear.Fast.Field 8 := CMlPolynomial.ofArray fastCoeffs 8
  let fastEvalPoint (i : Nat) : Vector KoalaBear.Fast.Field 8 :=
    Vector.ofFn fun j ↦ fastPoints.getD ((i % multilinearPointCount + j.val) % fastPoints.size) 0
  let checksumIterations := digestPeriod multilinearPointCount
  let coeffEval ← runTimedSpec
    { name := "multilinear-coeff-eval", representation := "CMlPolynomial", method := "eval",
      field := "KoalaBear.Field", inputShape := "8 vars, 256 coefficients, 32 points",
      digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomial.eval coeffPoly (evalPoint i))
    checksumKoalaBear
  let fastCoeffEval ← runTimedSpec
    { name := "multilinear-coeff-eval-fast", representation := "CMlPolynomial", method := "eval",
      field := "KoalaBear.Fast.Field", inputShape := "8 vars, 256 coefficients, 32 points",
      digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomial.eval fastCoeffPoly (fastEvalPoint i))
    checksumKoalaBearFast
  let coeffHorner ← runTimedSpec
    { name := "multilinear-coeff-horner", representation := "CMlPolynomial",
      method := "evalHorner", field := "KoalaBear.Field",
      inputShape := "8 vars, 256 coefficients, 32 points", digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomial.evalHorner coeffPoly (evalPoint i))
    checksumKoalaBear
  let fastCoeffHorner ← runTimedSpec
    { name := "multilinear-coeff-horner-fast", representation := "CMlPolynomial",
      method := "evalHorner", field := "KoalaBear.Fast.Field",
      inputShape := "8 vars, 256 coefficients, 32 points", digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomial.evalHorner fastCoeffPoly (fastEvalPoint i)) checksumKoalaBearFast
  pure ({
    groupKey := "multilinear-coeff-koalabear",
    title := "Multilinear coefficient-form evaluation (KoalaBear)",
    records := #[coeffEval, coeffHorner, fastCoeffEval, fastCoeffHorner]
  }, gen)

/-- Run KoalaBear hypercube-form multilinear evaluation benchmarks. -/
private def runKoalaBearMultilinearHypercube (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (evals, gen) := (koalaBearVector 256 false).run gen
  let (points, gen) := (koalaBearPoints 256).run gen
  let evalPoly : CMlPolynomialEval KoalaBear.Field 8 := CMlPolynomialEval.ofArray evals 8
  let evalPoint (i : Nat) : Vector KoalaBear.Field 8 :=
    Vector.ofFn fun j ↦ points.getD ((i % multilinearPointCount + j.val) % points.size) 0
  let fastEvals := koalaBearFastArray evals
  let fastPoints := koalaBearFastArray points
  let fastEvalPoly : CMlPolynomialEval KoalaBear.Fast.Field 8 :=
    CMlPolynomialEval.ofArray fastEvals 8
  let fastEvalPoint (i : Nat) : Vector KoalaBear.Fast.Field 8 :=
    Vector.ofFn fun j ↦ fastPoints.getD ((i % multilinearPointCount + j.val) % fastPoints.size) 0
  let checksumIterations := digestPeriod multilinearPointCount
  -- Every row reuses the same retained table across calls, so each `evalMleFold` call copies
  -- it on its first write. The group measures shared-table evaluation.
  let hypercubeEval ← runTimedSpec
    { name := "multilinear-hypercube-eval", representation := "CMlPolynomialEval",
      method := "eval", field := "KoalaBear.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomialEval.eval evalPoly (evalPoint i))
    checksumKoalaBear
  let fastHypercubeEval ← runTimedSpec
    { name := "multilinear-hypercube-eval-fast", representation := "CMlPolynomialEval",
      method := "eval", field := "KoalaBear.Fast.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomialEval.eval fastEvalPoly (fastEvalPoint i)) checksumKoalaBearFast
  let hypercubeMle ← runTimedSpec
    { name := "multilinear-hypercube-mle", representation := "CMlPolynomialEval",
      method := "evalMle", field := "KoalaBear.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomialEval.evalMle evalPoly (evalPoint i))
    checksumKoalaBear
  let fastHypercubeMle ← runTimedSpec
    { name := "multilinear-hypercube-mle-fast", representation := "CMlPolynomialEval",
      method := "evalMle", field := "KoalaBear.Fast.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomialEval.evalMle fastEvalPoly (fastEvalPoint i)) checksumKoalaBearFast
  let hypercubeMleFold ← runTimedSpec
    { name := "multilinear-hypercube-mle-fold", representation := "CMlPolynomialEval",
      method := "evalMleFold", field := "KoalaBear.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset (fun i ↦ CMlPolynomialEval.evalMleFold evalPoly (evalPoint i))
    checksumKoalaBear
  let fastHypercubeMleFold ← runTimedSpec
    { name := "multilinear-hypercube-mle-fold-fast", representation := "CMlPolynomialEval",
      method := "evalMleFold", field := "KoalaBear.Fast.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points, shared table",
      digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomialEval.evalMleFold fastEvalPoly (fastEvalPoint i))
    checksumKoalaBearFast
  pure ({
    groupKey := "multilinear-hypercube-koalabear",
    title := "Multilinear hypercube-form evaluation (KoalaBear)",
    records := #[hypercubeEval, hypercubeMle, hypercubeMleFold, fastHypercubeEval,
      fastHypercubeMle, fastHypercubeMleFold]
  }, gen)

/-- Benchmark runner for the KoalaBear Lagrange-basis (`eq`) table at 8 variables. -/
private def runKoalaBearLagrangeBasis (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (points, gen) := (koalaBearPoints 256).run gen
  let point (i : Nat) : Vector KoalaBear.Field 8 :=
    Vector.ofFn fun j ↦ points.getD ((i % multilinearPointCount + j.val) % points.size) 0
  let fastPoints := koalaBearFastArray points
  let fastPoint (i : Nat) : Vector KoalaBear.Fast.Field 8 :=
    Vector.ofFn fun j ↦ fastPoints.getD ((i % multilinearPointCount + j.val) % fastPoints.size) 0
  let checksumIterations := digestPeriod multilinearPointCount
  let shape := "8 vars, 256 table entries, 32 points"
  let sink : Array KoalaBear.Field → UInt64 :=
    arraySampleSink (fun x ↦ natSink (checksumKoalaBear x))
  let fastSink : Array KoalaBear.Fast.Field → UInt64 :=
    arraySampleSink (fun x ↦ natSink (checksumKoalaBearFast x))
  let spec ← runTimedSpec
    { name := "multilinear-lagrange-basis", representation := "Vector",
      method := "lagrangeBasis", field := "KoalaBear.Field", inputShape := shape,
      digestIterations := checksumIterations }
    preset (fun i ↦ (CMlPolynomialEval.lagrangeBasis (point i)).toArray)
    (checksumArray checksumKoalaBear) (sink := sink)
  let doubling ← runTimedSpec
    { name := "multilinear-lagrange-basis-doubling", representation := "Vector",
      method := "lagrangeBasisFast", field := "KoalaBear.Field", inputShape := shape,
      digestIterations := checksumIterations }
    preset (fun i ↦ (CMlPolynomialEval.lagrangeBasisFast (point i)).toArray)
    (checksumArray checksumKoalaBear) (sink := sink)
  let fastSpec ← runTimedSpec
    { name := "multilinear-lagrange-basis-fast", representation := "Vector",
      method := "lagrangeBasis", field := "KoalaBear.Fast.Field", inputShape := shape,
      digestIterations := checksumIterations }
    preset (fun i ↦ (CMlPolynomialEval.lagrangeBasis (fastPoint i)).toArray)
    (checksumArray checksumKoalaBearFast) (sink := fastSink)
  let fastDoubling ← runTimedSpec
    { name := "multilinear-lagrange-basis-doubling-fast", representation := "Vector",
      method := "lagrangeBasisFast", field := "KoalaBear.Fast.Field", inputShape := shape,
      digestIterations := checksumIterations }
    preset (fun i ↦ (CMlPolynomialEval.lagrangeBasisFast (fastPoint i)).toArray)
    (checksumArray checksumKoalaBearFast) (sink := fastSink)
  pure ({
    groupKey := "multilinear-lagrange-basis-koalabear",
    title := "Multilinear Lagrange-basis table (KoalaBear)",
    records := #[spec, doubling, fastSpec, fastDoubling]
  }, gen)

/-- Benchmark runner for KoalaBear many-polynomial MLE evaluation. -/
private def runKoalaBearMultilinearManyMle (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let valueCount := manyMlePolyCount * manyMleHypercubeSize
  let (values, gen) := (koalaBearVector valueCount false).run gen
  let (points, gen) := (koalaBearPoints manyMleVarCount).run gen
  let polys : Array (CMlPolynomialEval KoalaBear.Field manyMleVarCount) :=
    mlePolysOfFlatArray manyMlePolyCount manyMleVarCount values
  let x : Vector KoalaBear.Field manyMleVarCount :=
    Vector.ofFn fun j ↦ points.getD j.val 0
  let fastValues := koalaBearFastArray values
  let fastPoints := koalaBearFastArray points
  let fastPolys : Array (CMlPolynomialEval KoalaBear.Fast.Field manyMleVarCount) :=
    mlePolysOfFlatArray manyMlePolyCount manyMleVarCount fastValues
  let fastX : Vector KoalaBear.Fast.Field manyMleVarCount :=
    Vector.ofFn fun j ↦ fastPoints.getD j.val 0
  let checksumIterations := digestPeriod 1
  let scalar ← runTimedSpec
    { name := "multilinear-many-mle-scalar-loop", representation := "Array CMlPolynomialEval",
      method := "evalManyMle", field := "KoalaBear.Field", inputShape := manyMleShape,
      digestIterations := checksumIterations }
    preset (fun _ ↦ CMlPolynomialEval.evalManyMle polys x)
    (checksumArray checksumKoalaBear)
  let byLayers ← runTimedSpec
    { name := "multilinear-many-mle-by-layers", representation := "Array CMlPolynomialEval",
      method := "evalManyMleByLayers", field := "KoalaBear.Field", inputShape := manyMleShape,
      digestIterations := checksumIterations }
    preset (fun _ ↦ CMlPolynomialEval.evalManyMleByLayers polys x)
    (checksumArray checksumKoalaBear)
  let fastScalar ← runTimedSpec
    { name := "multilinear-many-mle-scalar-loop-fast", representation := "Array CMlPolynomialEval",
      method := "evalManyMle", field := "KoalaBear.Fast.Field", inputShape := manyMleShape,
      digestIterations := checksumIterations }
    preset (fun _ ↦ CMlPolynomialEval.evalManyMle fastPolys fastX)
    (checksumArray checksumKoalaBearFast)
  let fastByLayers ← runTimedSpec
    { name := "multilinear-many-mle-by-layers-fast", representation := "Array CMlPolynomialEval",
      method := "evalManyMleByLayers", field := "KoalaBear.Fast.Field", inputShape := manyMleShape,
      digestIterations := checksumIterations }
    preset
    (fun _ ↦ CMlPolynomialEval.evalManyMleByLayers fastPolys fastX)
    (checksumArray checksumKoalaBearFast)
  pure ({
    groupKey := manyMleKoalaBearGroupKey,
    title := manyMleKoalaBearTitle,
    records := #[scalar, byLayers, fastScalar, fastByLayers]
  }, gen)

/-- Run Goldilocks coefficient-form multilinear evaluation benchmarks. -/
private def runGoldilocksMultilinearCoeff (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (goldilocksCoeffs, gen) := (zmodArray Goldilocks.fieldSize 256 false).run gen
  let (goldilocksPoints, gen) := (zmodArray Goldilocks.fieldSize 256 false).run gen
  let goldilocksCoeffPoly : CMlPolynomial Goldilocks.Field 8 :=
    CMlPolynomial.ofArray goldilocksCoeffs 8
  let goldilocksEvalPoint (i : Nat) : Vector Goldilocks.Field 8 :=
    Vector.ofFn fun j ↦
      goldilocksPoints.getD ((i % multilinearPointCount + j.val) % goldilocksPoints.size) 0
  let checksumIterations := digestPeriod multilinearPointCount
  let goldilocksCoeffEval ← runTimedSpec
    { name := "multilinear-coeff-eval-goldilocks", representation := "CMlPolynomial",
      method := "eval", field := "Goldilocks.Field",
      inputShape := "8 vars, 256 coefficients, 32 points", digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomial.eval goldilocksCoeffPoly (goldilocksEvalPoint i)) checksumZMod
  let goldilocksCoeffHorner ← runTimedSpec
    { name := "multilinear-coeff-horner-goldilocks", representation := "CMlPolynomial",
      method := "evalHorner", field := "Goldilocks.Field",
      inputShape := "8 vars, 256 coefficients, 32 points", digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomial.evalHorner goldilocksCoeffPoly (goldilocksEvalPoint i))
    checksumZMod
  pure ({
    groupKey := "multilinear-coeff-goldilocks",
    title := "Multilinear coefficient-form evaluation (Goldilocks)",
    records := #[goldilocksCoeffEval, goldilocksCoeffHorner]
  }, gen)

/-- Run Goldilocks hypercube-form multilinear evaluation benchmarks. -/
private def runGoldilocksMultilinearHypercube (preset : BenchPreset) (gen : StdGen) :
    IO (BenchGroup × StdGen) := do
  let (goldilocksEvals, gen) := (zmodArray Goldilocks.fieldSize 256 false).run gen
  let (goldilocksPoints, gen) := (zmodArray Goldilocks.fieldSize 256 false).run gen
  let goldilocksEvalPoly : CMlPolynomialEval Goldilocks.Field 8 :=
    CMlPolynomialEval.ofArray goldilocksEvals 8
  let goldilocksEvalPoint (i : Nat) : Vector Goldilocks.Field 8 :=
    Vector.ofFn fun j ↦
      goldilocksPoints.getD ((i % multilinearPointCount + j.val) % goldilocksPoints.size) 0
  let checksumIterations := digestPeriod multilinearPointCount
  let goldilocksHypercubeEval ← runTimedSpec
    { name := "multilinear-hypercube-eval-goldilocks", representation := "CMlPolynomialEval",
      method := "eval", field := "Goldilocks.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points",
      digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomialEval.eval goldilocksEvalPoly (goldilocksEvalPoint i)) checksumZMod
  let goldilocksHypercubeMle ← runTimedSpec
    { name := "multilinear-hypercube-mle-goldilocks", representation := "CMlPolynomialEval",
      method := "evalMle", field := "Goldilocks.Field",
      inputShape := "8 vars, 256 hypercube values, 32 points",
      digestIterations := checksumIterations }
    preset
    (fun i ↦ CMlPolynomialEval.evalMle goldilocksEvalPoly (goldilocksEvalPoint i))
    checksumZMod
  pure ({
    groupKey := "multilinear-hypercube-goldilocks",
    title := "Multilinear hypercube-form evaluation (Goldilocks)",
    records := #[goldilocksHypercubeEval, goldilocksHypercubeMle]
  }, gen)

/-- Multilinear benchmark suite entries. -/
def multilinearTasks : List BenchTask := [
  BenchTask.fromGroupRunner
    ⟨"multilinear-coeff-koalabear", "Multilinear coefficient-form evaluation (KoalaBear)"⟩
    runKoalaBearMultilinearCoeff,
  BenchTask.fromGroupRunner
    ⟨"multilinear-hypercube-koalabear", "Multilinear hypercube-form evaluation (KoalaBear)"⟩
    runKoalaBearMultilinearHypercube,
  BenchTask.fromGroupRunner
    ⟨"multilinear-lagrange-basis-koalabear", "Multilinear Lagrange-basis table (KoalaBear)"⟩
    runKoalaBearLagrangeBasis,
  BenchTask.fromGroupRunner
    ⟨manyMleKoalaBearGroupKey, manyMleKoalaBearTitle⟩
    runKoalaBearMultilinearManyMle,
  BenchTask.fromGroupRunner
    ⟨"multilinear-coeff-goldilocks", "Multilinear coefficient-form evaluation (Goldilocks)"⟩
    runGoldilocksMultilinearCoeff,
  BenchTask.fromGroupRunner
    ⟨"multilinear-hypercube-goldilocks",
      "Multilinear hypercube-form evaluation (Goldilocks)"⟩
    runGoldilocksMultilinearHypercube
]

end CompPolyBench
