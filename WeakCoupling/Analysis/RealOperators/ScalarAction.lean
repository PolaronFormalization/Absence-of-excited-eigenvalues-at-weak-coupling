module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuity of real scalar multiplication

A continuous complex scalar action restricts to a continuous real scalar action when the two module structures form a scalar tower.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Analysis.RealOperators

theorem realContinuousSMulOfComplex {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] [IsScalarTower ℝ ℂ E] : ContinuousSMul ℝ E := by
  refine ⟨?_⟩
  have h : Continuous (fun z : ℝ × E => (z.1 : ℂ) • z.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
  convert h using 1
  funext z
  exact (algebraMap_smul ℂ z.1 z.2).symm

end WeakCoupling.Analysis.RealOperators
