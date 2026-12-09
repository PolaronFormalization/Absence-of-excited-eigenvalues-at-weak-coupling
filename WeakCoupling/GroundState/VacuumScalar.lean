module

public import WeakCoupling.GroundState.ScalarIdentities
public import WeakCoupling.GroundState.VacuumColumn

/-!
# Vacuum Scalar

Scalar vacuum normalization and vanishing singular source on the vacuum. Only the
vacuum's form-domain lift is used.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem oneParticleEnergyProjection_vacuum (P : Fock.Momentum) :
    Energy.oneParticleProjection P (Interaction.vacuumEnergyLift P) = 0 := by
  apply Energy.oneParticleEmbedding_injective P
  rw [Energy.oneParticleProjection_intertwines,Interaction.vacuumEnergyLift_embedding,map_zero,
    Fock.oneParticleExtraction_apply,Fock.vacuum_succ,map_zero]

theorem sourceLoad_vacuum (g : ℝ) (P : Fock.Momentum) :
    Energy.sourceLoad g P (Interaction.vacuumEnergyLift P) = 0 := by
  change Energy.oneParticleSourceLoad g P (Energy.oneParticleProjection P (Interaction.vacuumEnergyLift P)) = 0
  rw [oneParticleEnergyProjection_vacuum,map_zero]

theorem vacuum_inner_self : ⟪Fock.vacuum,Fock.vacuum⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,Fock.vacuum_norm]
  norm_num

theorem form_vacuum_diagonal (g : ℝ) (P : Fock.Momentum) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (Interaction.vacuumEnergyLift P) = (‖P‖^2 : ℂ) := by
  rw [form_vacuum_column,Interaction.vacuumEnergyLift_embedding,vacuum_inner_self,
    sourceLoad_vacuum,mul_one,add_zero]

end WeakCoupling.GroundState
