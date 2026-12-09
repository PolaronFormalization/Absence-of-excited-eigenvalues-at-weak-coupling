module

public import WeakCoupling.Resolvent.Auxiliary.Sandwich

/-!
# Inverting the normalized interaction

For sufficiently small coupling the normalized interaction has norm at most one half. The Neumann inverse of identity plus interaction is two-sided, positive, and bounded by two.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

def normalizedOperator (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  1 + interactionOperator g n e p he

def normalizedInverse (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (_hg : |g| ≤ 1) (_hsmall : resolventConstant * |g| ≤ 1/2) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  Analysis.Operators.neumannInverse (-(interactionOperator g n e p he))

theorem interactionOperator_norm_half (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) :
    ‖interactionOperator g n e p he‖ ≤ 1/2 :=
  (interactionOperator_norm_le g n e p he hg).trans hsmall

theorem normalizedOperator_isSelfAdjoint (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    (normalizedOperator g n e p he).adjoint = normalizedOperator g n e p he := by
  simp only [normalizedOperator,map_add,ContinuousLinearMap.adjoint_one,
    interactionOperator_isSelfAdjoint]

theorem normalizedInverse_left (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) :
    normalizedInverse g n e p he hg hsmall * normalizedOperator g n e p he = 1 := by
  have hn : ‖-(interactionOperator g n e p he)‖ < 1 := by
    exact (ContinuousLinearMap.opNorm_neg (interactionOperator g n e p he)).trans_lt
      ((interactionOperator_norm_half g n e p he hg hsmall).trans_lt (by norm_num))
  simpa only [normalizedInverse,normalizedOperator,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_left (-(interactionOperator g n e p he)) hn

theorem normalizedInverse_right (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) :
    normalizedOperator g n e p he * normalizedInverse g n e p he hg hsmall = 1 := by
  have hn : ‖-(interactionOperator g n e p he)‖ < 1 := by
    exact (ContinuousLinearMap.opNorm_neg (interactionOperator g n e p he)).trans_lt
      ((interactionOperator_norm_half g n e p he hg hsmall).trans_lt (by norm_num))
  simpa only [normalizedInverse,normalizedOperator,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_right (-(interactionOperator g n e p he)) hn

theorem normalizedInverse_norm_le (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) :
    ‖normalizedInverse g n e p he hg hsmall‖ ≤ 2 := by
  have hn : ‖-(interactionOperator g n e p he)‖ ≤ 1/2 := by
    exact (ContinuousLinearMap.opNorm_neg (interactionOperator g n e p he)).trans_le
      (interactionOperator_norm_half g n e p he hg hsmall)
  have h := Analysis.Operators.neumannInverse_norm_le (-(interactionOperator g n e p he)) hn (by norm_num : (1/2 : ℝ) < 1)
  norm_num at h
  exact h

theorem normalizedOperator_lower (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) (u : Hamiltonian.HighSectorSpace n) :
    (1/2 : ℝ)*‖u‖^2 ≤ (⟪u,normalizedOperator g n e p he u⟫_ℂ).re := by
  have hT := interactionOperator_norm_half g n e p he hg hsmall
  have hTu : ‖interactionOperator g n e p he u‖ ≤ (1/2 : ℝ)*‖u‖ :=
    ((interactionOperator g n e p he).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg u))
  have hab := (Complex.abs_re_le_norm (⟪u,interactionOperator g n e p he u⟫_ℂ)).trans
    (norm_inner_le_norm (𝕜 := ℂ) u (interactionOperator g n e p he u))
  have hl := neg_le_of_abs_le hab
  have hi : (⟪u,u⟫_ℂ).re = ‖u‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  simp only [normalizedOperator,add_apply,one_apply_eq_self,
    inner_add_right,Complex.add_re,hi]
  nlinarith [norm_nonneg u]

theorem normalizedInverse_nonnegative (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2) (z : Hamiltonian.HighSectorSpace n) :
    0 ≤ (⟪z,normalizedInverse g n e p he hg hsmall z⟫_ℂ).re := by
  apply Analysis.Operators.inverse_nonnegative _ _ (normalizedOperator_isSelfAdjoint g n e p he)
  · intro u
    exact congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T u)
      (normalizedInverse_right g n e p he hg hsmall)
  · intro u
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (sq_nonneg ‖u‖)).trans
      (normalizedOperator_lower g n e p he hg hsmall u)

end WeakCoupling.Resolvent.Auxiliary
