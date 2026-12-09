module

public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic

/-!
# Mixed bounds for bounded forms

The norm of a bounded sesquilinear form is characterized by its mixed estimate. This
transfers between bounds on pairings and bounds on the form as a continuous map.
-/

@[expose] public section
noncomputable section
namespace WeakCoupling.Analysis

open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma form_norm_le_iff (b : MathPhys.BoundedForm E) {C : ℝ} (hC : 0 ≤ C) :
    ‖b‖ ≤ C ↔ ∀ u v : E, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  constructor
  · intro h u v
    exact (ContinuousLinearMap.le_opNorm₂ b u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (norm_nonneg u)) (norm_nonneg v))
  · intro h
    apply b.opNorm_le_bound hC
    intro u
    exact (b u).opNorm_le_bound (mul_nonneg hC (norm_nonneg u)) (h u)

end WeakCoupling.Analysis
