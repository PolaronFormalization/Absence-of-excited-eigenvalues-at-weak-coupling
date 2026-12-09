module

public import WeakCoupling.Interaction.Bounds.EnergyIdentity
public import WeakCoupling.Interaction.LiebYamazaki.TailBound

/-!
# Tail Sharp

The sharp finite-tail product estimate on the full form domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

theorem tail_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (x : EnergySpace P) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P x x - Interaction.cutoffForm g L hL P x x‖ ≤
      tailConstant * |g| / Real.sqrt L * Interaction.Bounds.energyKineticNorm P x * ‖Energy.numberCoordinates P x‖ := by
  apply Interaction.Bounds.boundedForm_core_diagonal_extension P
    (Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P - Interaction.cutoffForm g L hL P)
    (fun y => tailConstant * |g| / Real.sqrt L * Interaction.Bounds.energyKineticNorm P y * ‖Energy.numberCoordinates P y‖)
    ((continuous_const.mul (Interaction.Bounds.energyKineticNorm_continuous P)).mul (Energy.numberCoordinates P).continuous.norm) _ x
  intro u
  rw [Interaction.Bounds.energyKineticNorm_core,Interaction.Bounds.coreEnergyNumberCoordinates_eq]
  exact tail_core_bound g L Λ hL hLΛ P u

theorem tail_bound_number (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (x : EnergySpace P) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P x x - Interaction.cutoffForm g L hL P x x‖ ≤
      tailConstant * |g| / Real.sqrt L * Interaction.Bounds.energyKineticNorm P x *
        ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
          (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity)
            (Fock.numberFormRootInput (Energy.numberCoordinates P x)))‖ := by
  rw [Interaction.Bounds.numberForm_shiftedRoot_norm]
  exact tail_bound g L Λ hL hLΛ P x

end WeakCoupling.Interaction.LiebYamazaki