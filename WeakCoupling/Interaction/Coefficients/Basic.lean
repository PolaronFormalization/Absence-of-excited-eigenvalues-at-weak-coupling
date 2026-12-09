module

public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
# Singular interaction coefficients

The Fröhlich coefficient and its ultraviolet cutoff are measurable functions.
Their pointwise identities and positivity properties are used to estimate the
cutoff fields.
-/

@[expose] public section
noncomputable section
namespace WeakCoupling.Interaction.Coefficients

def formFactor (α : ℝ) (k : _root_.Fock.Momentum) : ℝ := Real.sqrt α / ‖k‖

@[simp] lemma v_at_origin (α : ℝ) : formFactor α 0 = 0 := by simp [formFactor]

lemma formFactor_measurable (α : ℝ) : Measurable (formFactor α) := by
  unfold formFactor
  fun_prop

lemma formFactor_nonneg (α : ℝ) (k : _root_.Fock.Momentum) : 0 ≤ formFactor α k :=
  div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

lemma formFactor_sq {α : ℝ} (hα : 0 ≤ α) (k : _root_.Fock.Momentum) :
    (formFactor α k) ^ 2 = α / ‖k‖ ^ 2 := by
  rw [formFactor, div_pow, Real.sq_sqrt hα]

def cutoff (α Λ : ℝ) (k : _root_.Fock.Momentum) : ℝ :=
  if ‖k‖ ≤ Λ then formFactor α k else 0

lemma cutoff_measurable (α Λ : ℝ) : Measurable (cutoff α Λ) := by
  unfold cutoff
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (formFactor_measurable α) measurable_const

end WeakCoupling.Interaction.Coefficients