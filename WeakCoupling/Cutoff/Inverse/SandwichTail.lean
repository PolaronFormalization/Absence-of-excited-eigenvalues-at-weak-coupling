module

public import WeakCoupling.Cutoff.Inverse.Sandwich

/-!
# The tail of the normalized interaction

The ultraviolet tail estimate passes through the auxiliary coordinate maps. It bounds
the operator-norm difference between the normalized cutoff interaction and its singular
limit.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

theorem interactionOperator_error (g Λ : ℝ) (hΛ : 1 ≤ Λ)
    (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    ‖interactionOperator g Λ (zero_lt_one.trans_le hΛ) n e p he -
      Resolvent.Auxiliary.interactionOperator g n e p he‖ ≤ 3*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ := by
  let A := interactionForm g Λ (zero_lt_one.trans_le hΛ) n e p he
  let B := Resolvent.Auxiliary.interactionForm g n e p he
  have hrep : interactionOperator g Λ (zero_lt_one.trans_le hΛ) n e p he -
      Resolvent.Auxiliary.interactionOperator g n e p he = Analysis.Forms.formRepresentative (A-B) := by
    apply Analysis.Forms.formRepresentative_unique
    intro w u
    change A w u-B w u = ⟪w,Analysis.Forms.formRepresentative A u-Analysis.Forms.formRepresentative B u⟫_ℂ
    rw [inner_sub_right,← Analysis.Forms.formRepresentative_spec,← Analysis.Forms.formRepresentative_spec]
  rw [hrep]
  let theta := Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ
  have htheta : 0 ≤ theta := div_nonneg (mul_nonneg Interaction.LiebYamazaki.tailConstant_pos.le (abs_nonneg g)) (Real.sqrt_nonneg _)
  have hC : 3*theta = 3*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ := by dsimp only [theta]; ring
  rw [← hC]
  apply Analysis.Forms.formRepresentative_norm_le _ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) htheta)
  intro w u
  change ‖Interaction.cutoffForm g Λ (zero_lt_one.trans_le hΛ) (-p)
      (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u) -
      Interaction.form g (-p) (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u)‖ ≤ _
  have ht := Interaction.singular_cutoff_error g Λ hΛ (-p) (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u)
  change ‖Interaction.form g (-p) (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u) -
      Interaction.cutoffForm g Λ (zero_lt_one.trans_le hΛ) (-p)
        (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u)‖ ≤
      theta*‖Resolvent.Auxiliary.energyLift n e p he w‖ * ‖Resolvent.Auxiliary.energyLift n e p he u‖ at ht
  rw [norm_sub_rev]
  have hm := mul_le_mul (Resolvent.Auxiliary.energyLift_norm_le n e p he w) (Resolvent.Auxiliary.energyLift_norm_le n e p he u)
    (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg w))
  calc
    _ ≤ theta*‖Resolvent.Auxiliary.energyLift n e p he w‖ * ‖Resolvent.Auxiliary.energyLift n e p he u‖ := ht
    _ = theta*(‖Resolvent.Auxiliary.energyLift n e p he w‖ * ‖Resolvent.Auxiliary.energyLift n e p he u‖) := by ring
    _ ≤ theta*((Real.sqrt 3*‖w‖)*(Real.sqrt 3*‖u‖)) := mul_le_mul_of_nonneg_left hm htheta
    _ = (3*theta)*‖w‖ * ‖u‖ := by
      calc
        _ = (Real.sqrt 3)^2*theta*‖w‖ * ‖u‖ := by ring
        _ = _ := by simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end WeakCoupling.Cutoff.Inverse
