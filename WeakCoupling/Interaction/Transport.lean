module

public import WeakCoupling.Interaction.Cutoff

/-!
# Transport

Cutoff field forms agree under the change of energy-space coordinates between different
total momenta.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction

theorem energyNumberCoordinates_change (P Q : Fock.Momentum) (u : EnergySpace Q) :
    Energy.numberCoordinates P (Energy.coordinateChange P Q u) = Energy.numberCoordinates Q u := by
  apply Fock.numberFormEmbedding_injective
  rw [Energy.numberCoordinates_intertwines, Energy.numberCoordinates_intertwines,
    Energy.coordinateChange_intertwines]

theorem smearedForm_change (P Q : Fock.Momentum) (f : Fock.OneParticleSpace)
    (w u : EnergySpace Q) :
    smearedForm P f (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u) =
      smearedForm Q f w u := by
  change smearedPairing P f (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u) =
    smearedPairing Q f w u
  rw [smearedPairing_apply, smearedPairing_apply]
  change ⟪Energy.embedding P (Energy.coordinateChange P Q w),
    Fock.Field.fieldRestriction f (Energy.numberCoordinates P (Energy.coordinateChange P Q u))⟫_ℂ = _
  rw [Energy.coordinateChange_intertwines, energyNumberCoordinates_change]
  rfl

theorem cutoffForm_change (g Λ : ℝ) (hΛ : 0 < Λ) (P Q : Fock.Momentum)
    (w u : EnergySpace Q) :
    cutoffForm g Λ hΛ P (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u) =
      cutoffForm g Λ hΛ Q w u :=
  smearedForm_change P Q (cutoffFormFactorL2 g Λ hΛ) w u

end WeakCoupling.Interaction
