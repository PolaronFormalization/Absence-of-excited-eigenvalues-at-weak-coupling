module

public import WeakCoupling.Fock.Core.Density

/-!
# The annihilation field is determined by its sector formula

The sector formula on the finite-particle core uniquely determines the continuous
annihilation field. Its number-energy norm identity and its actions on vacuum and one-
particle vectors follow from this characterization.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock

/-- The source core formula, including one common outer null set for all
particle sectors and the distinguished-coordinate representative. -/
def HasCoreAnnihilationFormula
    (A : NumberFormSpace →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum)) : Prop :=
  ∀ u : Core.domain, ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
    (kernelFixedInclusion n
      (ordinarySectorKernel n ((A (Core.numberLift u) k) n)) : Fock.AmbientSector n)
      =ᵐ[Fock.sectorMeasure n]
        (fun K => (Real.sqrt (n+1 : ℕ) : ℂ) •
          sectorInclusion n ((u : Fock.Space) (n+1))
            ((Fock.splitCoordinates n 0).symm (k,K)))

theorem annihilationField_core_formula : HasCoreAnnihilationFormula annihilationField := by
  intro u
  simpa only [Core.numberLift_embedding] using
    annihilationField_representative_common_ae (Core.numberLift u)

theorem coreAnnihilationFormula_agreement
    (A : NumberFormSpace →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum))
    (hA : HasCoreAnnihilationFormula A) (u : Core.domain) :
    A (Core.numberLift u) = annihilationField (Core.numberLift u) := by
  apply Lp.ext
  filter_upwards [hA u, annihilationField_core_formula u] with k hk hcanonical
  apply lp.ext
  funext n
  apply (ordinarySectorKernel n).injective
  apply (kernelFixedInclusion n).injective
  exact Lp.ext ((hk n).trans (hcanonical n).symm)

/-- Uniqueness uses density in the number graph norm. -/
theorem annihilationField_unique
    (A : NumberFormSpace →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum))
    (hA : HasCoreAnnihilationFormula A) : A = annihilationField := by
  apply DFunLike.ext'
  apply A.continuous.ext_on Core.numberLift_denseRange annihilationField.continuous
  rintro x ⟨u, rfl⟩
  exact coreAnnihilationFormula_agreement A hA u

theorem existsUnique_coreAnnihilationField :
    ∃! A : NumberFormSpace →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum),
      HasCoreAnnihilationFormula A :=
  ⟨annihilationField, annihilationField_core_formula, fun A hA => annihilationField_unique A hA⟩

theorem coreAnnihilationField_norm_sq (x : NumberFormSpace) :
    ‖annihilationField x‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * ‖numberFormEmbedding x n‖ ^ 2 :=
  (annihilationField_norm_sq x).trans (numberFormRoot_norm x)

theorem coreAnnihilationField_numberRoot_norm (x : NumberFormSpace) :
    ‖annihilationField x‖ ^ 2 =
      ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (numberFormRootInput x)‖ ^ 2 :=
  annihilationField_norm_sq x

theorem coreAnnihilationField_projection (m : ℕ) (x : NumberFormSpace) :
    annihilationField (numberFormHighProjection (m+1) x) =
      (highSectorProjection m).compLp (annihilationField x) :=
  annihilationField_highProjection m x

theorem coreAnnihilationField_vacuum : annihilationField numberVacuumLift = 0 :=
  annihilationField_vacuum

theorem coreAnnihilationField_oneParticle (f : Fock.OneParticleSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      annihilationField (numberOneParticleLift f) k = f k • Fock.vacuum :=
  annihilationField_oneParticle_ae f

end WeakCoupling.Fock
