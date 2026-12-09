module

public import WeakCoupling.Energy.Domains.WeightedOperations

/-!
# Conjugation on symmetric sectors

Complex conjugation preserves the L² norm and the symmetric sector subspace. Its
physical representative is pointwise complex conjugation, including the vacuum sector.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

def ambientConjugation (n : ℕ) (u : Fock.AmbientSector n) : Fock.AmbientSector n :=
  Complex.conjCLE.toContinuousLinearMap.compLp u

theorem ambientConjugation_ae (n : ℕ) (u : Fock.AmbientSector n) :
    ambientConjugation n u =ᵐ[Fock.sectorMeasure n] (fun k => (starRingEnd ℂ) (u k)) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp u

theorem ambientConjugation_norm (n : ℕ) (u : Fock.AmbientSector n) :
    ‖ambientConjugation n u‖ = ‖u‖ := by
  have hn := (ambientConjugation_ae n u).mono (fun k hk => by
    have h : ‖ambientConjugation n u k‖ = ‖u k‖ := by rw [hk, RCLike.norm_conj]
    exact h)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.symm.le)))

theorem ambientConjugation_symmetric (n : ℕ) (u : Fock.AmbientSector n)
    (hu : u ∈ Fock.symmetricSector n) : ambientConjugation n u ∈ Fock.symmetricSector n := by
  apply (Fock.symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (Fock.symmetricSector_mem_iff n u).mp hu τ
  have ha := ambientConjugation_ae n u
  filter_upwards [ha, (Fock.permute_preserving n τ).quasiMeasurePreserving.ae ha,
    hs] with k hk ht hs
  simp only [Fock.permute_eq] at ht
  rw [ht, hk, hs]

def sectorConjugation (n : ℕ) (u : Fock.Sector n) : Fock.Sector n :=
  Fock.Currying.symmetricProjection n (ambientConjugation n (Energy.physicalSector n u))

theorem sectorConjugation_physical (n : ℕ) (u : Fock.Sector n) :
    Energy.physicalSector n (sectorConjugation n u) = ambientConjugation n (Energy.physicalSector n u) := by
  have hi (v : Fock.Sector n) :
      Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n v) = Energy.physicalSector n v := by
    cases n <;> rfl
  have hu : Energy.physicalSector n u ∈ Fock.symmetricSector n := by
    rw [← hi u]
    exact (Fock.scalarSmearingKernelFixed_iff n _).mp (Fock.ordinarySectorKernel n u).property
  rw [← hi (sectorConjugation n u)]
  exact Fock.Currying.kernelRepresentative_sliceProjection n _ ((Fock.scalarSmearingKernelFixed_iff n _).mpr
    (ambientConjugation_symmetric n _ hu))

theorem sectorConjugation_norm (n : ℕ) (u : Fock.Sector n) :
    ‖sectorConjugation n u‖ = ‖u‖ := by
  rw [← (Energy.physicalSector n).norm_map (sectorConjugation n u), sectorConjugation_physical,
    ambientConjugation_norm, LinearIsometry.norm_map]

end WeakCoupling.Energy.Domains
