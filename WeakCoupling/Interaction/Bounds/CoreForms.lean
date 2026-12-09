module

public import WeakCoupling.Interaction.Cutoff
public import WeakCoupling.Fock.Core.Lifts

/-!
# Core Forms

The cutoff field pairing agrees with the interaction form on the bounded-momentum core.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Bounds

theorem coreEnergyNumberCoordinates_eq (P : Fock.Momentum) (u : Fock.Core.domain) :
    Energy.numberCoordinates P (Fock.Core.energyLift P u) = Fock.Core.numberLift u := by
  apply Fock.numberFormEmbedding_injective
  rw [Energy.numberCoordinates_intertwines, Fock.Core.energyLift_embedding, Fock.Core.numberLift_embedding]

theorem smearedForm_core_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (w u : Fock.Core.domain) :
    Interaction.smearedForm P f (Fock.Core.energyLift P w) (Fock.Core.energyLift P u) =
      ⟪(w : Fock.Space),Fock.Field.fieldRestriction f (Fock.Core.numberLift u)⟫_ℂ := by
  rw [Interaction.smearedForm_apply, Interaction.smearedPairing_apply]
  change ⟪Energy.embedding P (Fock.Core.energyLift P w),
    Fock.Field.fieldRestriction f (Energy.numberCoordinates P (Fock.Core.energyLift P u))⟫_ℂ = _
  rw [Fock.Core.energyLift_embedding, coreEnergyNumberCoordinates_eq]

theorem smearedForm_core_momentum_independent (P Q : Fock.Momentum) (f : Fock.OneParticleSpace)
    (w u : Fock.Core.domain) :
    Interaction.smearedForm P f (Fock.Core.energyLift P w) (Fock.Core.energyLift P u) =
      Interaction.smearedForm Q f (Fock.Core.energyLift Q w) (Fock.Core.energyLift Q u) := by
  rw [smearedForm_core_apply, smearedForm_core_apply]

theorem cutoffForm_core_apply (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (w u : Fock.Core.domain) :
    Interaction.cutoffForm g Λ hΛ P (Fock.Core.energyLift P w) (Fock.Core.energyLift P u) =
      ⟪(w : Fock.Space),Fock.initialSmearedField (Interaction.cutoffFormFactorL2 g Λ hΛ)
        (Fock.numberFormRootInput (Fock.Core.numberLift u))⟫_ℂ := by
  change Interaction.smearedForm P (Interaction.cutoffFormFactorL2 g Λ hΛ)
    (Fock.Core.energyLift P w) (Fock.Core.energyLift P u) = _
  rw [smearedForm_core_apply, Fock.Field.fieldRestriction_eq_ordinaryField]

end WeakCoupling.Interaction.Bounds
