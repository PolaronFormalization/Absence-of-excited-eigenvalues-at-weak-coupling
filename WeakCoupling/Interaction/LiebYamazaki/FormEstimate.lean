module

public import WeakCoupling.Interaction.LiebYamazaki.CoreEstimate
public import WeakCoupling.Interaction.Bounds.Extension

/-!
# Energy Estimate

The cutoff-uniform Lieb–Yamazaki inequalities on the form domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction.LiebYamazaki

theorem cutoff_bound (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (x : EnergySpace P) (theta : ℝ) (ht : 0 < theta) :
    ‖Interaction.cutoffForm g Λ hΛ P x x‖ ≤
      theta * Energy.freeEnergy P (Energy.embedding P x) +
        remainderConstant * (g^2/theta + g^4/theta^3) * ‖Energy.embedding P x‖^2 := by
  apply Interaction.Bounds.boundedForm_core_diagonal_extension P (Interaction.cutoffForm g Λ hΛ P)
    (fun y => theta * Energy.freeEnergy P (Energy.embedding P y) +
      remainderConstant * (g^2/theta + g^4/theta^3) * ‖Energy.embedding P y‖^2)
    ((continuous_const.mul (Interaction.Bounds.freeEnergy_embedding_continuous P)).add
      (continuous_const.mul ((Energy.embedding P).continuous.norm.pow 2))) _ x
  intro u
  rw [Fock.Core.energyLift_embedding]
  exact cutoff_bound_core g Λ hΛ P u theta ht

theorem cutoff_bound_small (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (x : EnergySpace P) (theta : ℝ) (ht : 0 < theta) (hg : |g| ≤ theta) :
    ‖Interaction.cutoffForm g Λ hΛ P x x‖ ≤
      theta * Energy.freeEnergy P (Energy.embedding P x) +
        (2*remainderConstant*g^2/theta) * ‖Energy.embedding P x‖^2 := by
  apply Interaction.Bounds.boundedForm_core_diagonal_extension P (Interaction.cutoffForm g Λ hΛ P)
    (fun y => theta * Energy.freeEnergy P (Energy.embedding P y) +
      (2*remainderConstant*g^2/theta) * ‖Energy.embedding P y‖^2)
    ((continuous_const.mul (Interaction.Bounds.freeEnergy_embedding_continuous P)).add
      (continuous_const.mul ((Energy.embedding P).continuous.norm.pow 2))) _ x
  intro u
  rw [Fock.Core.energyLift_embedding]
  exact cutoff_bound_small_core g Λ hΛ P u theta ht hg

end WeakCoupling.Interaction.LiebYamazaki