module

public import WeakCoupling.Cutoff.Inverse.SandwichTail
public import WeakCoupling.Resolvent.Auxiliary.Neumann

/-!
# The normalized cutoff inverse

The normalized cutoff operator is inverted by a Neumann series. The inverse has uniform
norm bounds, and the inverse-difference identity gives quantitative convergence to the
singular inverse.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

def normalizedOperator (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  1 + interactionOperator g Λ hΛ n e p he

def normalizedInverse (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (_hg : |g| ≤ 1) (_hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  Analysis.Operators.neumannInverse (-(interactionOperator g Λ hΛ n e p he))

variable (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem normalizedInverse_left :
    normalizedInverse g Λ hΛ n e p he hg hsmall *
      normalizedOperator g Λ hΛ n e p he = 1 := by
  have hn : ‖-(interactionOperator g Λ hΛ n e p he)‖ < 1 :=
    (ContinuousLinearMap.opNorm_neg (interactionOperator g Λ hΛ n e p he)).trans_lt
      (((interactionOperator_norm_le g Λ hΛ n e p he hg).trans hsmall).trans_lt (by norm_num))
  simpa only [normalizedInverse,normalizedOperator,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_left (-(interactionOperator g Λ hΛ n e p he)) hn

theorem normalizedInverse_right :
    normalizedOperator g Λ hΛ n e p he *
      normalizedInverse g Λ hΛ n e p he hg hsmall = 1 := by
  have hn : ‖-(interactionOperator g Λ hΛ n e p he)‖ < 1 :=
    (ContinuousLinearMap.opNorm_neg (interactionOperator g Λ hΛ n e p he)).trans_lt
      (((interactionOperator_norm_le g Λ hΛ n e p he hg).trans hsmall).trans_lt (by norm_num))
  simpa only [normalizedInverse,normalizedOperator,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_right (-(interactionOperator g Λ hΛ n e p he)) hn

theorem normalizedInverse_norm_le :
    ‖normalizedInverse g Λ hΛ n e p he hg hsmall‖ ≤ 2 := by
  have hn : ‖-(interactionOperator g Λ hΛ n e p he)‖ ≤ 1/2 :=
    (ContinuousLinearMap.opNorm_neg (interactionOperator g Λ hΛ n e p he)).trans_le
      ((interactionOperator_norm_le g Λ hΛ n e p he hg).trans hsmall)
  have h := Analysis.Operators.neumannInverse_norm_le (-(interactionOperator g Λ hΛ n e p he)) hn
    (by norm_num : (1/2 : ℝ) < 1)
  norm_num at h
  exact h

theorem normalizedInverse_difference :
    normalizedInverse g Λ hΛ n e p he hg hsmall - Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall =
      normalizedInverse g Λ hΛ n e p he hg hsmall *
        (Resolvent.Auxiliary.normalizedOperator g n e p he-normalizedOperator g Λ hΛ n e p he) *
          Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall :=
  Analysis.Operators.inverse_sub_identity _ _ _ _ (normalizedInverse_left g Λ hΛ n e p he hg hsmall)
    (Resolvent.Auxiliary.normalizedInverse_right g n e p he hg hsmall)

theorem normalizedInverse_norm_difference :
    ‖normalizedInverse g Λ hΛ n e p he hg hsmall - Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall‖ ≤
      4*‖interactionOperator g Λ hΛ n e p he-Resolvent.Auxiliary.interactionOperator g n e p he‖ := by
  let R := normalizedInverse g Λ hΛ n e p he hg hsmall
  let Q := Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall
  let D := Resolvent.Auxiliary.normalizedOperator g n e p he-normalizedOperator g Λ hΛ n e p he
  have hD : D = -(interactionOperator g Λ hΛ n e p he-Resolvent.Auxiliary.interactionOperator g n e p he) := by
    dsimp only [D,Resolvent.Auxiliary.normalizedOperator,normalizedOperator]
    abel
  have hDn : ‖D‖ = ‖interactionOperator g Λ hΛ n e p he-Resolvent.Auxiliary.interactionOperator g n e p he‖ :=
    (congrArg norm hD).trans (ContinuousLinearMap.opNorm_neg _)
  have hR : ‖R‖ ≤ 2 := normalizedInverse_norm_le g Λ hΛ n e p he hg hsmall
  have hQ : ‖Q‖ ≤ 2 := Resolvent.Auxiliary.normalizedInverse_norm_le g n e p he hg hsmall
  have hboth : ‖R‖*‖Q‖ ≤ 4 := by
    have h := mul_le_mul hR hQ (norm_nonneg Q) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at h
    exact h
  rw [normalizedInverse_difference]
  change ‖(R.comp D).comp Q‖ ≤ _
  calc
    _ ≤ ‖R.comp D‖*‖Q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖R‖*‖D‖)*‖Q‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg Q)
    _ = (‖R‖*‖Q‖)*‖D‖ := by ring
    _ ≤ 4*‖D‖ := mul_le_mul_of_nonneg_right hboth (norm_nonneg D)
    _ = _ := by rw [hDn]

theorem normalizedInverse_error (hΛone : 1 ≤ Λ) :
    ‖normalizedInverse g Λ hΛ n e p he hg hsmall - Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall‖ ≤
      12*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ := by
  calc
    _ ≤ 4*‖interactionOperator g Λ hΛ n e p he-Resolvent.Auxiliary.interactionOperator g n e p he‖ :=
      normalizedInverse_norm_difference g Λ hΛ n e p he hg hsmall
    _ ≤ 4*(3*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ) :=
      mul_le_mul_of_nonneg_left (interactionOperator_error g Λ hΛone n e p he) (by norm_num)
    _ = _ := by ring

end WeakCoupling.Cutoff.Inverse
