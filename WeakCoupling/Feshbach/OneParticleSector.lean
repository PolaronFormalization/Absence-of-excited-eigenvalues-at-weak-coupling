module

public import WeakCoupling.Feshbach.OneParticleNorm
public import WeakCoupling.GroundState.VacuumDecomposition

/-!
# One Particle Sector

The one-particle form column and full vacuum/one/high energy decomposition used by the
Schur elimination.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem energyLift_sector (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.sectorProjection P 1 (energyLift P f) = energyLift P f := by
  apply Energy.embedding_injective P
  rw [Energy.sectorProjection_intertwines,energyLift_physical,
    ← Fock.oneParticleInclusion_extraction,Fock.oneParticleExtraction_inclusion]

theorem singularInteraction_onePhonon (g : ℝ) (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    Interaction.form g P (energyLift P f) (energyLift P h) = 0 := by
  have hs := Interaction.form_sector_selection g P 1 1 (energyLift P f)
    (energyLift P h) (by omega) (by omega)
  simpa only [energyLift_sector] using hs

theorem form_onePhonon (g : ℝ) (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    (Hamiltonian.form g P none).form (energyLift P f) (energyLift P h) = ⟪f,h⟫_ℂ := by
  rw [Hamiltonian.form_singular_apply,freeForm_onePhonon,singularInteraction_onePhonon,add_zero]

theorem oneParticleEnergyProjection_lift (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.oneParticleProjection P (energyLift P f) = f := by
  apply Energy.oneParticleEmbedding_injective P
  rw [Energy.oneParticleProjection_intertwines,energyLift_physical,Fock.oneParticleExtraction_inclusion]

theorem sourceLoad_onePhonon (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.sourceLoad g P (energyLift P f) = Energy.oneParticleSourceLoad g P f := by
  change Energy.oneParticleSourceLoad g P (Energy.oneParticleProjection P (energyLift P f)) = _
  rw [oneParticleEnergyProjection_lift]

theorem fock_vacuum_one_high_decomposition (u : Fock.Space) :
    Fock.vacuumInclusion (u 0) + Fock.oneParticleInclusion (Fock.oneParticleExtraction u) + Fock.highSectorProjection 2 u = u := by
  rw [Fock.oneParticleInclusion_extraction]
  apply lp.ext
  funext n
  change lp.single 2 0 (u 0) n + lp.single 2 1 (u 1) n + Fock.highSectorProjection 2 u n = u n
  cases n with
  | zero => simp only [lp.single_apply_self,lp.single_apply_ne 2 1 (u 1) (by omega : 0 ≠ 1),
      Fock.highSectorProjection_apply,show ¬2 ≤ (0 : ℕ) by omega,ite_false,add_zero]
  | succ n =>
    cases n with
    | zero => simp only [lp.single_apply_self,lp.single_apply_ne 2 0 (u 0) (by omega : 1 ≠ 0),
        Fock.highSectorProjection_apply,show ¬2 ≤ (1 : ℕ) by omega,ite_false,zero_add,add_zero]
    | succ n => simp only [lp.single_apply_ne 2 0 (u 0) (by omega : n+1+1 ≠ 0),
        lp.single_apply_ne 2 1 (u 1) (by omega : n+1+1 ≠ 1),Fock.highSectorProjection_apply,
        show 2 ≤ n+1+1 by omega,ite_true,zero_add]

theorem energy_vacuum_one_high_decomposition (P : Fock.Momentum) (u : EnergySpace P) :
    GroundState.vacuumCoefficient (Energy.embedding P u) • Interaction.vacuumEnergyLift P +
      energyLift P (Energy.oneParticleProjection P u) +
      (Hamiltonian.highEnergyProject P 2 u : EnergySpace P) = u := by
  apply Energy.embedding_injective P
  rw [map_add,map_add,map_smul,Interaction.vacuumEnergyLift_embedding,energyLift_physical,
    Energy.oneParticleProjection_intertwines]
  change GroundState.vacuumCoefficient (Energy.embedding P u) • Fock.vacuum +
    Fock.oneParticleInclusion (Fock.oneParticleExtraction (Energy.embedding P u)) +
    Energy.embedding P (Energy.highProjection P 2 u) = Energy.embedding P u
  rw [Energy.highProjection_intertwines,← GroundState.vacuumInclusion_eq_smul,GroundState.vacuumCoefficient_apply]
  exact fock_vacuum_one_high_decomposition (Energy.embedding P u)

end WeakCoupling.Feshbach
