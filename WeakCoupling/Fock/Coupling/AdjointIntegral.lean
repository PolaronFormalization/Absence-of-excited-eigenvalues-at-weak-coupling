module

public import WeakCoupling.Fock.Coupling.TwoParticle
public import WeakCoupling.Fock.Annihilation.Symmetry

/-!
# The adjoint coupling as an integral

Two-particle coordinates and their measure-preserving exchange identify the adjoint
coupling with an integral over one phonon momentum. The formula is stated almost
everywhere on physical L² representatives.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Coupling

def twoParticleCoordinates (k l : Fock.Momentum) : Fock.Configuration 2 :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Fock.Momentum)).symm (k,l)

theorem twoParticleCoordinates_preserving :
    MeasurePreserving (fun p : Fock.Momentum × Fock.Momentum => twoParticleCoordinates p.1 p.2)
      ((volume : Measure Fock.Momentum).prod volume) (Fock.sectorMeasure 2) :=
  (measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure Fock.Momentum))).symm _

theorem oneParticleCoordinates_inverse_preserving :
    MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm
      (volume : Measure Fock.Momentum) (Fock.sectorMeasure 1) :=
  (measurePreserving_funUnique (volume : Measure Fock.Momentum) (Fin 1)).symm _

theorem insert_oneParticleCoordinates (l k : Fock.Momentum) :
    (Fock.splitCoordinates 1 0).symm
      (l,(MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm k) = twoParticleCoordinates l k := by
  funext i
  fin_cases i
  · exact Fock.insertCoordinate_same 1 0 l _
  · exact Fock.insertCoordinate_succAbove 1 0 l _ (0 : Fin 1)

theorem twoParticleCoordinates_swap (k l : Fock.Momentum) :
    (fun i => twoParticleCoordinates k l ((Equiv.swap (0 : Fin 2) 1) i)) =
      twoParticleCoordinates l k := by
  funext i
  fin_cases i <;> simp [twoParticleCoordinates]

theorem physical_twoParticle_symmetry_ae (z : Fock.Sector 2) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ᵐ l ∂(volume : Measure Fock.Momentum),
      Energy.physicalSector 2 z (twoParticleCoordinates l k) =
        Energy.physicalSector 2 z (twoParticleCoordinates k l) := by
  have hs := (Fock.symmetricSector_mem_iff 2 (Energy.physicalSector 2 z)).mp
    (Fock.Annihilation.physicalSector_symmetric 2 z) (Equiv.swap (0 : Fin 2) 1)
  have hp := twoParticleCoordinates_preserving.quasiMeasurePreserving.ae hs
  have hprod : ∀ᵐ p ∂((volume : Measure Fock.Momentum).prod volume),
      Energy.physicalSector 2 z (twoParticleCoordinates p.2 p.1) =
        Energy.physicalSector 2 z (twoParticleCoordinates p.1 p.2) := by
    filter_upwards [hp] with p hp
    exact (congrArg (fun K => Energy.physicalSector 2 z K)
      (twoParticleCoordinates_swap p.1 p.2)).symm.trans hp
  exact Measure.ae_ae_of_ae_prod hprod

theorem highToOne_integral (v : Fock.OneParticleSpace) (z : Hamiltonian.HighSectorSpace 2) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Integrable (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
        Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l)) volume ∧
      highToOne v z k = (Real.sqrt 2 : ℂ) *
        ∫ l : Fock.Momentum, (starRingEnd ℂ) (v l) *
          Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l) := by
  have hi := oneParticleCoordinates_inverse_preserving.quasiMeasurePreserving.ae
    (Fock.smeared_annihilation_sector_integral v 1 ((z : Fock.Space) 2))
  have he : Fock.oneParticleCoordinate (highToOne v z) =
      Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1
        ((z : Fock.Space) 2) := by
    rw [highToOne_sector,Fock.oneParticleCoordinate.apply_symm_apply]
  have hr := oneParticleCoordinate_ae (highToOne v z)
  rw [he] at hr
  have hr' := oneParticleCoordinates_inverse_preserving.quasiMeasurePreserving.ae hr
  filter_upwards [hi,hr',physical_twoParticle_symmetry_ae ((z : Fock.Space) 2)] with k hk hr hs
  have hfun : (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
      Fock.sectorInclusion 1 ((z : Fock.Space) 2)
        ((Fock.splitCoordinates 1 0).symm
          (l,(MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm k))) =
      (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
        Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates l k)) := by
    funext l
    rw [insert_oneParticleCoordinates]
    rfl
  have hint : Integrable (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
      Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates l k)) volume := by
    have hi0 := hk.1
    rw [hfun] at hi0
    exact hi0
  have hcongr : (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
      Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates l k)) =ᵐ[volume]
      (fun l : Fock.Momentum => (starRingEnd ℂ) (v l) *
        Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l)) := by
    filter_upwards [hs] with l hl
    rw [hl]
  refine ⟨hint.congr hcongr, ?_⟩
  have hvalue : highToOne v z k = (Real.sqrt 2 : ℂ) *
      ∫ l : Fock.Momentum, (starRingEnd ℂ) (v l) *
        Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates l k) := by
    have hv := hk.2
    rw [hfun] at hv
    exact hr.symm.trans hv
  exact hvalue.trans (congrArg (fun a : ℂ => (Real.sqrt 2 : ℂ) * a) (integral_congr_ae hcongr))

end WeakCoupling.Fock.Coupling
