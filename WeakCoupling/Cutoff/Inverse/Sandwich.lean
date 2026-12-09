module

public import WeakCoupling.Cutoff.Inverse.CutoffMixed
public import WeakCoupling.Resolvent.Auxiliary.Sandwich

/-!
# The normalized cutoff interaction operator

Pulling the cutoff interaction back through the auxiliary energy coordinates gives a
bounded Hermitian form. Its representing operator is self-adjoint and has the small norm
required for inversion.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

def interactionForm (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    MathPhys.BoundedForm (Hamiltonian.HighSectorSpace n) :=
  ((ContinuousLinearMap.compL ℂ (Hamiltonian.HighSectorSpace n) (EnergySpace (-p)) ℂ).flip
    (Resolvent.Auxiliary.energyLift n e p he)).comp
      ((Interaction.cutoffForm g Λ hΛ (-p)).comp (Resolvent.Auxiliary.energyLift n e p he))

theorem interactionForm_apply (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (w u : Hamiltonian.HighSectorSpace n) :
    interactionForm g Λ hΛ n e p he w u =
      Interaction.cutoffForm g Λ hΛ (-p) (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u) := rfl

def interactionOperator (g Λ : ℝ) (hΛ : 0 < Λ) (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  Analysis.Forms.formRepresentative (interactionForm g Λ hΛ n e p he)

theorem interactionOperator_isSelfAdjoint (g Λ : ℝ) (hΛ : 0 < Λ)
    (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    (interactionOperator g Λ hΛ n e p he).adjoint =
      interactionOperator g Λ hΛ n e p he := by
  apply Analysis.Forms.formRepresentative_isSelfAdjoint
  intro w u
  exact Interaction.cutoffForm_hermitian g Λ hΛ (-p)
    (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u)

theorem interactionOperator_norm_le (g Λ : ℝ) (hΛ : 0 < Λ)
    (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) (hg : |g| ≤ 1) :
    ‖interactionOperator g Λ hΛ n e p he‖ ≤ Resolvent.Auxiliary.resolventConstant * |g| := by
  apply Analysis.Forms.formRepresentative_norm_le _ (mul_nonneg Resolvent.Auxiliary.resolventConstant_pos.le (abs_nonneg g))
  intro w u
  rw [interactionForm_apply]
  have h := interaction_mixed_small g Λ hΛ (-p)
    (Resolvent.Auxiliary.energyLift n e p he w) (Resolvent.Auxiliary.energyLift n e p he u) hg
  have hm := mul_le_mul (Resolvent.Auxiliary.energyLift_norm_le n e p he w) (Resolvent.Auxiliary.energyLift_norm_le n e p he u)
    (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg w))
  calc
    _ ≤ Interaction.mixedConstant * |g| * ‖Resolvent.Auxiliary.energyLift n e p he w‖ * ‖Resolvent.Auxiliary.energyLift n e p he u‖ := h
    _ = (Interaction.mixedConstant * |g|)*(‖Resolvent.Auxiliary.energyLift n e p he w‖ * ‖Resolvent.Auxiliary.energyLift n e p he u‖) := by ring
    _ ≤ (Interaction.mixedConstant * |g|)*((Real.sqrt 3*‖w‖)*(Real.sqrt 3*‖u‖)) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg Interaction.mixedConstant_pos.le (abs_nonneg g))
    _ = Resolvent.Auxiliary.resolventConstant * |g| * ‖w‖ * ‖u‖ := by
      dsimp only [Resolvent.Auxiliary.resolventConstant]
      calc
        _ = (Real.sqrt 3)^2*Interaction.mixedConstant * |g| * ‖w‖ * ‖u‖ := by
          ring
        _ = _ := by simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end WeakCoupling.Cutoff.Inverse
