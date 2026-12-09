module

public import WeakCoupling.Feshbach.OneParticleSector

/-!
# Cross Sectors

Full-domain free orthogonality and absence of vacuum/high coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem highEnergy_low_coordinate (P : Fock.Momentum) (n m : ℕ) (hm : m < n)
    (u : Hamiltonian.HighEnergySpace P n) : Energy.embedding P (u : EnergySpace P) m = 0 := by
  have hp := (Hamiltonian.highSector_mem_iff n (Hamiltonian.highEnergyEmbedding P n u)).mp
    (Hamiltonian.highEnergyEmbedding P n u).property
  have h := congrArg (fun v : Fock.Space => v m) hp
  simpa only [Fock.highSectorProjection_apply,show ¬n ≤ m by omega,ite_false,
    Hamiltonian.highEnergyEmbedding_apply] using h.symm

theorem energySectorProjection_high_two_one (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    Energy.sectorProjection P 1 (u : EnergySpace P) = 0 := by
  apply Energy.embedding_injective P
  rw [Energy.sectorProjection_intertwines,map_zero,_root_.Fock.sectorProjection_apply,
    highEnergy_low_coordinate P 2 1 (by omega) u]
  exact lp.single_zero _ _

theorem oneParticleEnergyProjection_high_two (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    Energy.oneParticleProjection P (u : EnergySpace P) = 0 := by
  apply Energy.oneParticleEmbedding_injective P
  rw [Energy.oneParticleProjection_intertwines,map_zero,Fock.oneParticleExtraction_apply,
    highEnergy_low_coordinate P 2 1 (by omega) u,map_zero]

theorem sourceLoad_high_two (g : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    Energy.sourceLoad g P (u : EnergySpace P) = 0 := by
  change Energy.oneParticleSourceLoad g P (Energy.oneParticleProjection P u) = 0
  rw [oneParticleEnergyProjection_high_two,map_zero]

theorem high_energy_orthogonal (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    ⟪energyLift P f,(u : EnergySpace P)⟫_ℂ = 0 := by
  rw [← energyLift_sector P f,Energy.sectorProjection_pairing,
    energySectorProjection_high_two_one,inner_zero_right]

theorem high_physical_orthogonal (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    ⟪Energy.embedding P (energyLift P f),Energy.embedding P (u : EnergySpace P)⟫_ℂ = 0 := by
  have hs := congrArg (Energy.embedding P) (energyLift_sector P f)
  rw [Energy.sectorProjection_intertwines] at hs
  rw [← hs,Fock.sectorProjection_pairing,_root_.Fock.sectorProjection_apply,
    highEnergy_low_coordinate P 2 1 (by omega) u,lp.single_zero,inner_zero_right]

theorem freeForm_onePhonon_high (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    Energy.Domains.freeForm P (energyLift P f) u = 0 := by
  rw [Energy.Domains.freeForm_apply,high_energy_orthogonal,
    high_physical_orthogonal,sub_self]

theorem form_high_onePhonon (g : ℝ) (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (u : EnergySpace P) (energyLift P f) =
      ⟪u,coupling g P f⟫_ℂ := by
  rw [Hamiltonian.form_singular_apply,Energy.Domains.freeForm_hermitian,
    freeForm_onePhonon_high,star_zero,zero_add]
  exact (coupling_spec g P f u).symm

end WeakCoupling.Feshbach
