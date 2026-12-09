module

public import WeakCoupling.Interaction.Bounds.Extension
public import WeakCoupling.Interaction.LiebYamazaki.TailBound

/-!
# Tail Extension

Uniform tail control extended in the energy norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction.LiebYamazaki

theorem tail_diagonal_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (x : EnergySpace P) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P x x -
      Interaction.cutoffForm g L hL P x x‖ ≤
      (tailConstant * |g| / Real.sqrt L) * ‖x‖^2 := by
  let C := tailConstant * |g| / Real.sqrt L
  have hC : 0 ≤ C := div_nonneg (mul_nonneg tailConstant_pos.le (abs_nonneg g))
    (Real.sqrt_nonneg L)
  apply Interaction.Bounds.boundedForm_core_diagonal_extension P
    (Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P - Interaction.cutoffForm g L hL P)
    (fun y => C * ‖y‖^2) (continuous_const.mul (continuous_norm.pow 2)) _ x
  intro u
  have hn : ‖Fock.Core.numberLift u‖ ≤ ‖Fock.Core.energyLift P u‖ := by
    rw [← Interaction.Bounds.coreEnergyNumberCoordinates_eq P u]
    exact Energy.numberCoordinates_norm_le P _
  have he := Energy.embedding_norm_identity P (Fock.Core.energyLift P u)
  rw [Fock.Core.energyLift_embedding] at he
  have hd : (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) ≤ ‖Fock.Core.energyLift P u‖^2 :=
    (Interaction.Bounds.coreKineticComponent_bound P u).trans (by nlinarith [sq_nonneg ‖(u : Fock.Space)‖])
  have hs : Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) ≤ ‖Fock.Core.energyLift P u‖ := by
    exact (Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hp : Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) * ‖Fock.Core.numberLift u‖ ≤
      ‖Fock.Core.energyLift P u‖^2 := by
    exact (mul_le_mul hs hn (norm_nonneg _) (norm_nonneg _)).trans_eq (pow_two _).symm
  change ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
    Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤ _
  exact (tail_core_bound g L Λ hL hLΛ P u).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp hC)

end WeakCoupling.Interaction.LiebYamazaki