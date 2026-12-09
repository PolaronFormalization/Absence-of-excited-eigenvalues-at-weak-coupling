module

public import WeakCoupling.Fock.Coupling.FirstMap

/-!
# The two-particle coupling formula

The one-to-high creation map has an explicit symmetric two-particle representative and
exchange symmetry. Its adjoint depends only on the two-particle sector of the high-
sector vector.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Coupling

theorem oneParticleCoordinate_ae (f : Fock.OneParticleSpace) :
    (Energy.physicalSector 1 (Fock.oneParticleCoordinate f) : Fock.Configuration 1 → ℂ) =ᵐ[Fock.sectorMeasure 1]
      fun K => f (K 0) := by
  change (Fock.sectorInclusion 0 (Fock.oneParticleCoordinate f) : Fock.Configuration 1 → ℂ) =ᵐ[_] _
  rw [Fock.oneParticleCoordinate_representative]
  exact Lp.coeFn_compMeasurePreserving f Fock.oneBosonCoordinate_preserving

theorem oneToHigh_twoParticle_ae (v f : Fock.OneParticleSpace) :
    (Energy.physicalSector 2 ((oneToHigh v f : Fock.Space) 2) : Fock.Configuration 2 → ℂ)
      =ᵐ[Fock.sectorMeasure 2] fun K =>
        (v (K 0) * f (K 1) + v (K 1) * f (K 0)) / (Real.sqrt 2 : ℂ) := by
  have hc := Fock.smearedCreationSector_ae v 1 (Fock.oneParticleCoordinate f)
  have hf := oneParticleCoordinate_ae f
  have hd : ∀ᵐ K ∂Fock.sectorMeasure 2, ∀ j : Fin 2,
      Energy.physicalSector 1 (Fock.oneParticleCoordinate f) (fun i => K (j.succAbove i)) =
        f ((fun i => K (j.succAbove i)) 0) := by
    apply ae_all_iff.mpr
    intro j
    exact (Fock.Core.ae_coordinate_deleted 1 j (Eventually.of_forall (fun _ => True.intro)) hf).mono
      (fun _ h => h.2)
  rw [oneToHigh_physical,lp.single_apply_self]
  filter_upwards [hc,hd] with K hK hD
  change Energy.physicalSector 2
    (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1
      (Fock.oneParticleCoordinate f)) K = _ at hK
  rw [hK]
  change ((Real.sqrt (1+1 : ℕ) : ℂ)⁻¹) *
    (∑ j : Fin 2, v (K j) * Energy.physicalSector 1 (Fock.oneParticleCoordinate f) (fun i => K (j.succAbove i))) = _
  simp only [hD,Fin.sum_univ_two]
  change (Real.sqrt 2 : ℂ)⁻¹ * (v (K 0) * f (K 1) + v (K 1) * f (K 0)) = _
  ring

theorem oneToHigh_exchange (v f : Fock.OneParticleSpace) : oneToHigh v f = oneToHigh f v := by
  apply Subtype.ext
  apply lp.ext
  funext n
  by_cases hn : n = 2
  · subst n
    apply (Energy.physicalSector 2).injective
    apply Lp.ext
    filter_upwards [oneToHigh_twoParticle_ae v f,oneToHigh_twoParticle_ae f v] with K hv hf
    rw [hv,hf]
    ring
  · rw [oneToHigh_physical,oneToHigh_physical,
      lp.single_apply_ne _ _ _ hn,lp.single_apply_ne _ _ _ hn]

theorem highToOne_sector (v : Fock.OneParticleSpace) (z : Hamiltonian.HighSectorSpace 2) :
    highToOne v z = Fock.oneParticleCoordinate.symm
      (Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1
        ((z : Fock.Space) 2)) := by
  apply ext_inner_left ℂ
  intro f
  rw [← highToOne_pairing]
  change ⟪(oneToHigh v f : Fock.Space),(z : Fock.Space)⟫_ℂ = _
  rw [oneToHigh_physical,lp.inner_single_left,Fock.smeared_sector_pairing]
  have he := Fock.oneParticleCoordinate.inner_map_map f (Fock.oneParticleCoordinate.symm
    (Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1
      ((z : Fock.Space) 2)))
  rw [Fock.oneParticleCoordinate.apply_symm_apply] at he
  exact he

end WeakCoupling.Fock.Coupling
