module

public import WeakCoupling.Symmetry.NumberMaps
public import WeakCoupling.Hamiltonian.Sectors

/-!
# Sector Maps

Sector compatibility of the physical and energy symmetries.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Symmetry

theorem sectorConjugation_zero (n : ℕ) : Energy.Domains.sectorConjugation n 0 = 0 := by
  simpa only [zero_smul, map_zero] using Energy.Domains.sectorConjugation_smul n (0 : ℂ) (0 : Fock.Sector n)

theorem fockConjugation_highProjection (m : ℕ) (u : Fock.Space) :
    Energy.Domains.conjugation (Fock.highSectorProjection m u) = Fock.highSectorProjection m (Energy.Domains.conjugation u) := by
  apply lp.ext
  funext n
  by_cases hn : m ≤ n <;>
    simp [Fock.highSectorProjection_apply, hn, Energy.Domains.conjugation, sectorConjugation_zero]

theorem fockReflection_highProjection (m : ℕ) (u : Fock.Space) :
    Energy.Domains.reflection (Fock.highSectorProjection m u) = Fock.highSectorProjection m (Energy.Domains.reflection u) := by
  apply lp.ext
  funext n
  by_cases hn : m ≤ n <;>
    simp [Fock.highSectorProjection_apply, hn, Energy.Domains.reflection]

theorem energyConjugation_highProjection (P : Fock.Momentum) (m : ℕ) (u : EnergySpace P) :
    energyConjugation P (Energy.highProjection P m u) = Energy.highProjection P m (energyConjugation P u) := by
  apply Energy.embedding_injective P
  rw [energyConjugation_intertwines,Energy.highProjection_intertwines,
    Energy.highProjection_intertwines,energyConjugation_intertwines,fockConjugation_highProjection]

theorem energyReflection_highProjection (P : Fock.Momentum) (m : ℕ) (u : EnergySpace P) :
    energyReflection P (Energy.highProjection P m u) = Energy.highProjection (-P) m (energyReflection P u) := by
  apply Energy.embedding_injective (-P)
  rw [energyReflection_intertwines,Energy.highProjection_intertwines,
    Energy.highProjection_intertwines,energyReflection_intertwines,fockReflection_highProjection]

theorem highSector_conjugation_mem (n : ℕ) (u : Hamiltonian.HighSectorSpace n) : Energy.Domains.conjugation u ∈ Hamiltonian.HighSectorSpace n := by
  apply (Hamiltonian.highSector_mem_iff n _).mpr
  have hu : Fock.highSectorProjection n (u : Fock.Space) = (u : Fock.Space) :=
    (Hamiltonian.highSector_mem_iff n (u : Fock.Space)).mp u.property
  rw [← fockConjugation_highProjection,hu]

theorem highSector_reflection_mem (n : ℕ) (u : Hamiltonian.HighSectorSpace n) : Energy.Domains.reflection u ∈ Hamiltonian.HighSectorSpace n := by
  apply (Hamiltonian.highSector_mem_iff n _).mpr
  have hu : Fock.highSectorProjection n (u : Fock.Space) = (u : Fock.Space) :=
    (Hamiltonian.highSector_mem_iff n (u : Fock.Space)).mp u.property
  rw [← fockReflection_highProjection,hu]

theorem highEnergy_conjugation_mem (P : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace P n) :
    energyConjugation P u ∈ Hamiltonian.HighEnergySpace P n := by
  apply (Hamiltonian.highEnergy_mem_iff P n _).mpr
  have hu : Energy.highProjection P n (u : EnergySpace P) = (u : EnergySpace P) :=
    (Hamiltonian.highEnergy_mem_iff P n (u : EnergySpace P)).mp u.property
  rw [← energyConjugation_highProjection,hu]

theorem highEnergy_reflection_mem (P : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace P n) :
    energyReflection P u ∈ Hamiltonian.HighEnergySpace (-P) n := by
  apply (Hamiltonian.highEnergy_mem_iff (-P) n _).mpr
  have hu : Energy.highProjection P n (u : EnergySpace P) = (u : EnergySpace P) :=
    (Hamiltonian.highEnergy_mem_iff P n (u : EnergySpace P)).mp u.property
  rw [← energyReflection_highProjection,hu]

def highEnergyConjugation (P : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace P n) : Hamiltonian.HighEnergySpace P n :=
  ⟨energyConjugation P u,highEnergy_conjugation_mem P n u⟩

def highEnergyReflection (P : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace P n) : Hamiltonian.HighEnergySpace (-P) n :=
  ⟨energyReflection P u,highEnergy_reflection_mem P n u⟩

def highSectorConjugation (n : ℕ) (u : Hamiltonian.HighSectorSpace n) : Hamiltonian.HighSectorSpace n :=
  ⟨Energy.Domains.conjugation u,highSector_conjugation_mem n u⟩

def highSectorReflection (n : ℕ) (u : Hamiltonian.HighSectorSpace n) : Hamiltonian.HighSectorSpace n :=
  ⟨Energy.Domains.reflection u,highSector_reflection_mem n u⟩

end WeakCoupling.Symmetry
