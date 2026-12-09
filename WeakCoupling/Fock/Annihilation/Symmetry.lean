module

public import WeakCoupling.Fock.Annihilation.Sections

/-!
# Symmetry of the weighted sections

Multiplication by the fiber energy weight preserves symmetry in the remaining phonon
momenta. The weighted annihilation sections therefore lie in the symmetric sectors, and
projection back to those sectors preserves their physical representatives.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Annihilation

theorem physicalSector_symmetric (n : ℕ) (u : Fock.Sector n) :
    Energy.physicalSector n u ∈ Fock.symmetricSector n := by
  rw [← Fock.Core.kernelRepresentative_physical]
  exact (Fock.scalarSmearingKernelFixed_iff n _).mp (Fock.ordinarySectorKernel n u).property

theorem weightedPhysical_symmetric (Q : Fock.Momentum) (n : ℕ) (u : Fock.Sector n)
    (v : Fock.AmbientSector n)
    (hv : (fun K => (Froehlich.Fiber.energyWeight Q n K : ℂ) * Energy.physicalSector n u K)
      =ᵐ[Fock.sectorMeasure n] v) :
    v ∈ Fock.symmetricSector n := by
  let a : (MathPhys.L2.realMultiplier (Froehlich.Fiber.energyWeight Q n) (Fock.sectorMeasure n)).domain :=
    ⟨Energy.physicalSector n u, ⟨v, by simpa only [smul_eq_mul] using hv⟩⟩
  have he : MathPhys.L2.realMultiplier (Froehlich.Fiber.energyWeight Q n) (Fock.sectorMeasure n) a = v := by
    apply Lp.ext
    exact (MathPhys.L2.realMultiplier_ae (Froehlich.Fiber.energyWeight Q n) a).symm.trans
      (by simpa only [smul_eq_mul] using hv)
  rw [← he]
  exact Analysis.invariant_product_mem (Energy.weightInvariant Q n) a (physicalSector_symmetric n u)

theorem symmetric_sliceProjection_physical (n : ℕ) (v : Fock.AmbientSector n)
    (hv : v ∈ Fock.symmetricSector n) : Energy.physicalSector n (Fock.Currying.symmetricProjection n v) = v := by
  rw [← Fock.Core.kernelRepresentative_physical]
  exact Fock.Currying.kernelRepresentative_sliceProjection n v ((Fock.scalarSmearingKernelFixed_iff n v).mpr hv)

theorem movingAmbientSectorField_symmetric (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      movingAmbientSectorField P x n k ∈ Fock.symmetricSector n := by
  filter_upwards [movingAmbientSectorField_physical P x] with k hk
  intro n
  exact weightedPhysical_symmetric (P-k) n _ _ (hk n)

theorem movingAmbientField_symmetric (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      movingAmbientField P x k n ∈ Fock.symmetricSector n := by
  have ha := Fock.bochnerReconstruct_ae (volume : Measure Fock.Momentum)
    (fun n => Fock.AmbientSector n) (movingAmbientSectorSum P x)
  filter_upwards [ha, movingAmbientSectorField_symmetric P x] with k hk hs
  intro n
  have he : movingAmbientField P x k n = movingAmbientSectorField P x n k := hk n
  rw [he]
  exact hs n

end WeakCoupling.Fock.Annihilation
