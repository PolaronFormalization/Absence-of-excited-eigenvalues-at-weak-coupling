module

public import WeakCoupling.Fock.Coupling.AdjointIntegral
public import WeakCoupling.Fock.Commutators.Momentum

/-!
# The coupling adjoint pairs with the annihilation field

The two-particle integral formula agrees with the one-particle pairing against the
annihilation field. This identifies the adjoint coupling for every high-sector vector
represented by number form coordinates.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Coupling

theorem oneParticleExtraction_representative_ae (u : Fock.Space) :
    (Energy.physicalSector 1 (u 1) : Fock.Configuration 1 → ℂ) =ᵐ[Fock.sectorMeasure 1]
      fun K => Fock.oneParticleExtraction u (K 0) := by
  have h := oneParticleCoordinate_ae (Fock.oneParticleExtraction u)
  have he : Fock.oneParticleCoordinate (Fock.oneParticleExtraction u) = u 1 := by
    rw [Fock.oneParticleExtraction_apply,Fock.oneParticleCoordinate.apply_symm_apply]
  rw [he] at h
  exact h

theorem highToOne_numberField_ae
    (v : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) (z : Hamiltonian.HighSectorSpace 2)
    (hphysical : Fock.numberFormEmbedding x = (z : Fock.Space)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      highToOne v z k = ⟪Fock.oneParticleInclusion v,Fock.annihilationField x k⟫_ℂ := by
  have hsections := Fock.Commutators.annihilationField_physical_sections x 1
  rw [hphysical] at hsections
  filter_upwards [hsections,highToOne_integral v z] with k hk hi
  have hp := oneParticleCoordinates_inverse_preserving.quasiMeasurePreserving.ae hk
  have hr := oneParticleCoordinates_inverse_preserving.quasiMeasurePreserving.ae
    (oneParticleExtraction_representative_ae (Fock.annihilationField x k))
  have hextract : ∀ᵐ l ∂(volume : Measure Fock.Momentum),
      Fock.oneParticleExtraction (Fock.annihilationField x k) l = (Real.sqrt 2 : ℂ) *
        Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l) := by
    filter_upwards [hp,hr] with l hl hr
    calc
      Fock.oneParticleExtraction (Fock.annihilationField x k) l =
          Energy.physicalSector 1 ((Fock.annihilationField x k) 1)
            ((MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm l) := hr.symm
      _ = (Real.sqrt 2 : ℂ) *
          Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l) := by
        have hins := insert_oneParticleCoordinates k l
        change Energy.physicalSector 1 ((Fock.annihilationField x k) 1)
            ((MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm l) =
          (Real.sqrt 2 : ℂ) * Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l)
        exact hl.trans (by rw [hins]; rfl)
  symm
  rw [Fock.oneParticleInclusion_pairing,L2.inner_def]
  calc
    (∫ l : Fock.Momentum, ⟪v l,Fock.oneParticleExtraction (Fock.annihilationField x k) l⟫_ℂ) =
        ∫ l : Fock.Momentum, (Real.sqrt 2 : ℂ) * ((starRingEnd ℂ) (v l) *
          Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l)) := by
      apply integral_congr_ae
      filter_upwards [hextract] with l hl
      rw [hl]
      simp only [RCLike.inner_apply]
      ring
    _ = (Real.sqrt 2 : ℂ) * ∫ l : Fock.Momentum, (starRingEnd ℂ) (v l) *
          Energy.physicalSector 2 ((z : Fock.Space) 2) (twoParticleCoordinates k l) :=
      integral_const_mul _ _
    _ = highToOne v z k := hi.2.symm

end WeakCoupling.Fock.Coupling
