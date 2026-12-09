module

public import WeakCoupling.WeightedEquation.Operator.Linfty
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Multiplier

A bounded measurable real coefficient defines a bounded multiplication operator on L∞.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

variable (a : Fock.Momentum → ℝ) (ha : Measurable a) (C : ℝ) (hC : 0 ≤ C)
  (hb : ∀ᵐ q ∂volume, ‖a q‖ ≤ C)

def linftyMultiplierCoefficient : Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (memLp_top_of_bound ha.aestronglyMeasurable C hb).toLp a

theorem linftyMultiplierCoefficient_ae :
    linftyMultiplierCoefficient a ha C hb =ᵐ[volume] a := MemLp.coeFn_toLp _

def linftyMultiplier :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ ⊤ ⊤)
    (linftyMultiplierCoefficient a ha C hb)

theorem linftyMultiplier_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    linftyMultiplier a ha C hb f =ᵐ[volume] (fun q => a q*f q) := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder
    (r := (⊤ : ENNReal)) (linftyMultiplierCoefficient a ha C hb) f
  filter_upwards [h,linftyMultiplierCoefficient_ae a ha C hb] with q hq haQ
  simpa only [linftyMultiplier,ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply',haQ] using! hq

include hC in
theorem linftyMultiplier_norm_le : ‖linftyMultiplier a ha C hb‖ ≤ C := by
  have hCoeff : ‖linftyMultiplierCoefficient a ha C hb‖ ≤ C := by
    apply linftyReal_norm_le_of_ae_bound _ C hC
    filter_upwards [linftyMultiplierCoefficient_ae a ha C hb,hb] with q hq hbound
    simpa only [hq] using hbound
  have hHolder : ‖((ContinuousLinearMap.mul ℝ ℝ).holderL
      (volume : Measure Fock.Momentum) ⊤ ⊤ ⊤)‖ ≤ 1 :=
    (ContinuousLinearMap.norm_holderL_le (ContinuousLinearMap.mul ℝ ℝ)).trans
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  exact (((ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ ⊤ ⊤).le_opNorm
    (linftyMultiplierCoefficient a ha C hb)).trans
      ((mul_le_mul hHolder hCoeff (norm_nonneg _) zero_le_one).trans_eq (one_mul C))

end WeakCoupling.WeightedEquation.Operator
