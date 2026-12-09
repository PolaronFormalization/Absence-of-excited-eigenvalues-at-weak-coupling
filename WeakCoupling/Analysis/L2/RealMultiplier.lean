module

public import MathPhys
public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic
public import WeakCoupling.Analysis.Forms.CrossBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import WeakCoupling.Analysis.L2.Weighted
public import WeakCoupling.Analysis.L2.Dominated

/-!
# Bounded truncations of real multipliers

Restricting a real multiplier to the region where its magnitude is at most n gives a
coefficient bounded by n. The estimate controls multiplier cutoffs on weighted domains.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Analysis

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

lemma truncated_real_bound (m : X → ℝ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖(MathPhys.L2.realCutoffSet m n).indicator (fun x => (m x : ℂ)) x‖ ≤ (n : ℝ) := by
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ MathPhys.L2.realCutoffSet m n
  · have hle : |m x| ≤ (n : ℝ) := hx
    simpa only [Set.indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs] using hle
  · simp only [Set.indicator_of_notMem hx,norm_zero]
    exact Nat.cast_nonneg n

variable [CompleteSpace H]

end WeakCoupling.Analysis
