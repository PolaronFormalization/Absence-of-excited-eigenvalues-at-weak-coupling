module

public import WeakCoupling.Cutoff.Inverse.Coupling
public import WeakCoupling.Fock.Coupling.TwoParticle
public import WeakCoupling.Interaction.SectorSelection

/-!
# The one-particle to high-sector coupling

Projecting the cutoff field of a one-particle vector onto sectors with at least two particles removes the annihilation term. The remaining creation vector realizes the coupling functional in Fock space.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem highTwo_field_oneParticle (v f : Fock.OneParticleSpace) :
    Fock.highSectorProjection 2 (Fock.Field.fieldRestriction v (Fock.numberOneParticleLift f)) =
      (Fock.Coupling.oneToHigh v f : Fock.Space) := by
  apply lp.ext
  funext n
  rw [Fock.highSectorProjection_apply]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    change Fock.Field.annihilationRestriction v (Fock.numberOneParticleLift f) n +
      Fock.Field.creationRestriction v (Fock.numberOneParticleLift f) n = _
    rw [←Fock.Coupling.oneToHigh_eq_creation,Interaction.annihilationRestriction_sector,
      Fock.numberFormEmbedding_oneParticleLift,Fock.oneParticleInclusion_apply,
      lp.single_apply_ne _ _ _ (show n+1 ≠ 1 by omega),map_zero,zero_add]
  · rw [ite_eq_right hn,Fock.Coupling.oneToHigh_physical,
      lp.single_apply_ne _ _ _ (show n ≠ 2 by omega)]

theorem onePhononEnergyLift_number (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Energy.numberCoordinates P (Feshbach.energyLift P f) =
      Fock.numberOneParticleLift (Energy.oneParticleEmbedding P f) := by
  apply Fock.numberFormEmbedding_injective
  rw [Energy.numberCoordinates_intertwines,Feshbach.energyLift_physical,
    Fock.numberFormEmbedding_oneParticleLift]

theorem cutoffTwoSectorCouplingLoad_physical (g : ℝ) (P : Fock.Momentum)
    (Λ : Analysis.PositiveCutoff) (f : Energy.OneParticleSpace P) (w : Hamiltonian.HighEnergySpace P 2) :
    Cutoff.Inverse.couplingLoad g P Λ f w =
      ⟪Hamiltonian.highEnergyEmbedding P 2 w,
        Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f)⟫_ℂ := by
  rw [Cutoff.Inverse.couplingLoad_apply,Interaction.cutoffForm_apply,
    ←Fock.Field.fieldRestriction_eq_ordinaryField,onePhononEnergyLift_number]
  have hp := Fock.highSectorProjection_pairing 2
    (Energy.embedding P (w : EnergySpace P))
    (Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
      (Fock.numberOneParticleLift (Energy.oneParticleEmbedding P f)))
  have hw := (Hamiltonian.highSector_mem_iff 2 _).mp (Hamiltonian.highEnergyEmbedding P 2 w).property
  change Fock.highSectorProjection 2 (Energy.embedding P (w : EnergySpace P)) =
    Energy.embedding P (w : EnergySpace P) at hw
  rw [hw,highTwo_field_oneParticle] at hp
  exact hp

theorem cutoffTwoSectorCoupling_physicalLoad (g : ℝ) (P : Fock.Momentum)
    (Λ : Analysis.PositiveCutoff) (f : Energy.OneParticleSpace P) :
    Cutoff.Inverse.coupling g P Λ f = (Hamiltonian.highEnergyEmbedding P 2).adjoint
      (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f)) := by
  rw [Cutoff.Inverse.coupling_eq_loadRiesz]
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro w
  rw [cutoffTwoSectorCouplingLoad_physical]
  exact ((Hamiltonian.highEnergyEmbedding P 2).adjoint_inner_right w
    (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.oneParticleEmbedding P f))).symm

end WeakCoupling.Kernel.Construction
