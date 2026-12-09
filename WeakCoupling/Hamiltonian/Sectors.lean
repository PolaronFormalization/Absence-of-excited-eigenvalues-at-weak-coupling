module

public import WeakCoupling.Energy.Transport

/-!
# Sectors

Closed Fock and energy subspaces consisting of sectors above a fixed phonon number,
together with their inclusion maps.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Hamiltonian

abbrev HighSectorSpace (n : ℕ) :=
  (ContinuousLinearMap.id ℂ Fock.Space - Fock.highSectorProjection n).ker

abbrev HighEnergySpace (P : Fock.Momentum) (n : ℕ) :=
  (ContinuousLinearMap.id ℂ (EnergySpace P) - Energy.highProjection P n).ker

theorem highSector_mem_iff (n : ℕ) (u : Fock.Space) :
    u ∈ HighSectorSpace n ↔ Fock.highSectorProjection n u = u := by
  change u - Fock.highSectorProjection n u = 0 ↔ Fock.highSectorProjection n u = u
  exact sub_eq_zero.trans eq_comm

theorem highEnergy_mem_iff (P : Fock.Momentum) (n : ℕ) (u : EnergySpace P) :
    u ∈ HighEnergySpace P n ↔ Energy.highProjection P n u = u := by
  change u - Energy.highProjection P n u = 0 ↔ Energy.highProjection P n u = u
  exact sub_eq_zero.trans eq_comm

theorem energyHighProjection_idempotent_apply (P : Fock.Momentum) (n : ℕ) (u : EnergySpace P) :
    Energy.highProjection P n (Energy.highProjection P n u) = Energy.highProjection P n u := by
  apply Energy.embedding_injective P
  rw [Energy.highProjection_intertwines, Energy.highProjection_intertwines]
  exact congrArg (fun f : Fock.Space →L[ℂ] Fock.Space => f (Energy.embedding P u))
    (Fock.highSectorProjection_idempotent n)

def highSectorProject (n : ℕ) : Fock.Space →L[ℂ] HighSectorSpace n :=
  (Fock.highSectorProjection n).codRestrict _ (fun u => (highSector_mem_iff n _).mpr
    (congrArg (fun f : Fock.Space →L[ℂ] Fock.Space => f u)
      (Fock.highSectorProjection_idempotent n)))

def highEnergyProject (P : Fock.Momentum) (n : ℕ) : EnergySpace P →L[ℂ] HighEnergySpace P n :=
  (Energy.highProjection P n).codRestrict _ (fun u => (highEnergy_mem_iff P n _).mpr
    (energyHighProjection_idempotent_apply P n u))

theorem highSectorProject_surjective (n : ℕ) : Function.Surjective (highSectorProject n) := by
  intro u
  refine ⟨(u : Fock.Space), ?_⟩
  apply Subtype.ext
  exact (highSector_mem_iff n u).mp u.property

def highEnergyEmbedding (P : Fock.Momentum) (n : ℕ) : HighEnergySpace P n →L[ℂ] HighSectorSpace n :=
  ((Energy.embedding P).comp (HighEnergySpace P n).subtypeL).codRestrict _ (by
    intro u
    apply (highSector_mem_iff n _).mpr
    change Fock.highSectorProjection n (Energy.embedding P u) = Energy.embedding P u
    rw [← Energy.highProjection_intertwines, (highEnergy_mem_iff P n u).mp u.property])

theorem highEnergyEmbedding_apply (P : Fock.Momentum) (n : ℕ) (u : HighEnergySpace P n) :
    (highEnergyEmbedding P n u : Fock.Space) = Energy.embedding P u := rfl

end WeakCoupling.Hamiltonian
