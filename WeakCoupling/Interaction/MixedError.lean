module

public import WeakCoupling.Interaction.Limit

/-!
# Mixed Error

A uniform mixed-form estimate controls the difference between a cutoff interaction and
its ultraviolet limit.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction

theorem form_mixed_error (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (w u : EnergySpace P) :
    ‖(form g P - cutoffForm g Λ hΛ P) w u‖ ≤
      (LiebYamazaki.tailConstant * |g| / Real.sqrt Λ) * ‖w‖ * ‖u‖ := by
  have hn : ‖form g P - cutoffForm g Λ hΛ P‖ ≤ cutoffTailError g Λ :=
    (norm_sub_rev (form g P) (cutoffForm g Λ hΛ P)).trans_le
      (cutoffForm_limit_error g Λ Λ hΛ hΛ le_rfl P)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (norm_nonneg w)) (norm_nonneg u)
  exact (ContinuousLinearMap.le_opNorm₂ (form g P - cutoffForm g Λ hΛ P) w u).trans hm

theorem tail_diagonal (g Λ : ℝ) (hΛ : 1 ≤ Λ) (P : Fock.Momentum) (u : EnergySpace P) :
    ‖(form g P - cutoffForm g Λ (zero_lt_one.trans_le hΛ) P) u u‖ ≤
      (LiebYamazaki.tailConstant*|g|/Real.sqrt Λ)*‖u‖^2 := by
  exact (form_mixed_error g Λ (zero_lt_one.trans_le hΛ) P u u).trans_eq (by ring)

end WeakCoupling.Interaction
