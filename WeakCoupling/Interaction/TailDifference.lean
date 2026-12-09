module

public import WeakCoupling.Interaction.LiebYamazaki.TailNorm

/-!
# Tail Difference

The ultraviolet tail estimate bounds differences between two finite-cutoff interaction
forms uniformly in total momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Interaction

def cutoffTailError (g R : ℝ) : ℝ := LiebYamazaki.tailConstant * |g| / Real.sqrt R

theorem cutoffTailError_nonneg (g R : ℝ) : 0 ≤ cutoffTailError g R :=
  div_nonneg (mul_nonneg LiebYamazaki.tailConstant_pos.le (abs_nonneg g)) (Real.sqrt_nonneg R)

theorem cutoffTailError_tendsto (g : ℝ) : Tendsto (cutoffTailError g) atTop (𝓝 0) :=
  Real.tendsto_sqrt_atTop.const_div_atTop _

theorem cutoffForm_difference_norm (g R Λ Λ' : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hRΛ : R ≤ Λ) (hRΛ' : R ≤ Λ') (P : Fock.Momentum) :
    ‖cutoffForm g Λ hΛ P - cutoffForm g Λ' hΛ' P‖ ≤ cutoffTailError g R := by
  have hc : 0 ≤ LiebYamazaki.tailConstant * |g| := mul_nonneg LiebYamazaki.tailConstant_pos.le (abs_nonneg g)
  by_cases h : Λ ≤ Λ'
  · calc
      _ = ‖cutoffForm g Λ' hΛ' P - cutoffForm g Λ hΛ P‖ :=
        norm_sub_rev (cutoffForm g Λ hΛ P) (cutoffForm g Λ' hΛ' P)
      _ ≤ LiebYamazaki.tailConstant * |g| / Real.sqrt Λ := LiebYamazaki.tail_norm_bound g Λ Λ' hΛ h P
      _ ≤ cutoffTailError g R :=
        div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hRΛ)
  · have h' : Λ' ≤ Λ := le_of_not_ge h
    apply (LiebYamazaki.tail_norm_bound g Λ' Λ hΛ' h' P).trans
    exact div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hRΛ')

theorem cutoffForm_difference_diagonal (g R Λ Λ' : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (hΛ' : 0 < Λ') (hRΛ : R ≤ Λ) (hRΛ' : R ≤ Λ') (P : Fock.Momentum)
    (u : EnergySpace P) :
    ‖(cutoffForm g Λ hΛ P - cutoffForm g Λ' hΛ' P) u u‖ ≤
      cutoffTailError g R * ‖u‖^2 := by
  have h := ContinuousLinearMap.le_opNorm₂ (cutoffForm g Λ hΛ P - cutoffForm g Λ' hΛ' P) u u
  have hb := cutoffForm_difference_norm g R Λ Λ' hR hΛ hΛ' hRΛ hRΛ' P
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (norm_nonneg u)) (norm_nonneg u)
  exact h.trans (hm.trans_eq (by ring))

end WeakCoupling.Interaction
