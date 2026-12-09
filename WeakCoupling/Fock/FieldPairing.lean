module

public import WeakCoupling.Fock.AnnihilationField
public import WeakCoupling.Fock.Core.Fields
public import WeakCoupling.Fock.Kernel.Commutation

/-!
# Adjoint pairings and integral formulas for smeared fields

Sectorwise creation and annihilation pairings give the adjoint identity and norm
estimates on their graph domains. Smeared annihilation is also identified with the
Bochner integral of the momentum-dependent annihilation field.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Fock

theorem smeared_sector_pairing (f : Fock.OneParticleSpace) (n : ℕ)
    (w : Fock.Sector n) (u : Fock.Sector (n+1)) :
    ⟪sectorCreation ordinarySectorKernel (scalarSmearingKernel f) n w,u⟫_ℂ =
      ⟪w,sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n u⟫_ℂ :=
  sectorCreation_pairing ordinarySectorKernel (scalarSmearingKernel f) n w u

theorem smeared_adjoint_pairing (f : Fock.OneParticleSpace) (w u : NumberFormSpace) :
    ⟪Field.creationRestriction f w,numberFormEmbedding u⟫_ℂ =
      ⟪numberFormEmbedding w,Field.annihilationRestriction f u⟫_ℂ := by
  exact ccr_graph_pair_creation f (numberFormEmbedding w) (Field.creationRestriction f w)
    (numberFormEmbedding u) (Field.annihilationRestriction f u)
    ((smearedCreation f).mem_graph
      (smearedCreationRootInput f (numberFormRootInput w)))
    ((smearedAnnihilation f).mem_graph
      (smearedAnnihilationRootInput f (numberFormRootInput u)))

theorem smeared_creation_norm_identity (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    ‖Field.creationRestriction f u‖ ^ 2 = ‖Field.annihilationRestriction f u‖ ^ 2 +
      ‖f‖ ^ 2 * ‖numberFormEmbedding u‖ ^ 2 := by
  exact ordinaryCreation_norm_identity f
    (smearedAnnihilationRootInput f (numberFormRootInput u))
    (smearedCreationRootInput f (numberFormRootInput u)).property

theorem smeared_annihilation_norm_sq (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    ‖Field.annihilationRestriction f u‖ ^ 2 ≤
      ‖f‖ ^ 2 * (∑' m : ℕ, (m : ℝ) * ‖numberFormEmbedding u m‖ ^ 2) := by
  have h := Field.annihilationRestriction_sharp_bound f u
  change ‖Field.annihilationRestriction f u‖ ≤ _ at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h
  rw [mul_pow, numberFormRoot_norm] at hs
  exact hs

theorem smeared_creation_graph_bound (f : Fock.OneParticleSpace) :
    ‖Field.creationRestriction f‖ ≤ ‖f‖ := Field.creationRestriction_opNorm f

theorem smeared_annihilation_graph_bound (f : Fock.OneParticleSpace) :
    ‖Field.annihilationRestriction f‖ ≤ ‖f‖ := Field.annihilationRestriction_opNorm f

/-- This exact sector formula retains the source factor sqrt(n+1), including
the scalar vacuum output n=0. -/
theorem smeared_annihilation_sector_contraction (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector (n+1)) :
    sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n u =
      Analysis.L2.contraction volume f ((Real.sqrt (n+1 : ℕ) : ℂ) • Currying.curry n u) :=
  Field.ordinarySectorAnnihilation_contraction f n u

theorem smeared_annihilation_integrable (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • annihilationField u k) volume :=
  Field.annihilationRestriction_integrable f u

theorem smeared_annihilation_integral (f : Fock.OneParticleSpace) (u : NumberFormSpace) :
    Field.annihilationRestriction f u = ∫ k, (starRingEnd ℂ) (f k) • annihilationField u k :=
  Field.annihilationRestriction_integral f u

theorem ambient_contraction_sections (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.AmbientSector (n+1)) :
    ∀ᵐ K ∂Fock.sectorMeasure n,
      Integrable (fun k : Fock.Momentum => (starRingEnd ℂ) (f k) *
        u ((Fock.splitCoordinates n 0).symm (k,K))) volume ∧
      Analysis.L2.contraction volume f (Currying.ambientCurry n u) K =
        ∫ k : Fock.Momentum, (starRingEnd ℂ) (f k) *
          u ((Fock.splitCoordinates n 0).symm (k,K)) := by
  let v := splitUnitary n 0 u
  let w := Analysis.L2.swapProduct volume (Fock.sectorMeasure n) v
  have hw : w =ᵐ[(Fock.sectorMeasure n).prod (volume : Measure Fock.Momentum)]
      (fun p => u ((Fock.splitCoordinates n 0).symm (p.2,p.1))) :=
    (Analysis.L2.swapProduct_ae volume (Fock.sectorMeasure n) v).trans
      ((Measure.measurePreserving_swap (μ := Fock.sectorMeasure n)
        (ν := (volume : Measure Fock.Momentum))).quasiMeasurePreserving.ae
          (splitUnitary_ae n 0 u))
  have hsections := Measure.ae_ae_of_ae_prod hw
  have he : Analysis.L2.contraction volume f (Currying.ambientCurry n u) =
      Analysis.L2.spectatorContraction (Fock.sectorMeasure n) volume f w :=
    Field.contraction_inverseProduct_swap volume (Fock.sectorMeasure n) f v
  rw [he]
  filter_upwards [hsections, Analysis.L2.product_slice_memLp (Fock.sectorMeasure n) volume w,
    Analysis.L2.spectatorContractionClass_ae (Fock.sectorMeasure n) volume f w] with K hK hmem hvalue
  have hi := Analysis.L2.slice_contraction_integrable volume f hmem
  have hprod : (fun k : Fock.Momentum => (starRingEnd ℂ) (f k) • w (K,k)) =ᵐ[volume]
      (fun k => (starRingEnd ℂ) (f k) * u ((Fock.splitCoordinates n 0).symm (k,K))) := by
    filter_upwards [hK] with k hk
    rw [hk, smul_eq_mul]
  refine ⟨hi.congr hprod, ?_⟩
  exact hvalue.trans (integral_congr_ae hprod)

theorem smeared_annihilation_sector_integral (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector (n+1)) :
    ∀ᵐ K ∂Fock.sectorMeasure n,
      Integrable (fun k : Fock.Momentum => (starRingEnd ℂ) (f k) *
        sectorInclusion n u ((Fock.splitCoordinates n 0).symm (k,K))) volume ∧
      Energy.physicalSector n
        (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n u) K =
        (Real.sqrt (n+1 : ℕ) : ℂ) * (∫ k : Fock.Momentum, (starRingEnd ℂ) (f k) *
          sectorInclusion n u ((Fock.splitCoordinates n 0).symm (k,K))) := by
  let J : Fock.Sector n →ₗᵢ[ℂ] Fock.AmbientSector n := Energy.physicalSector n
  have hJ : Analysis.L2.amplify volume J.toContinuousLinearMap (Currying.curry n u) =
      Currying.sectorToAmbient n u := by
    apply Lp.ext
    filter_upwards [Analysis.L2.amplify_ae volume J.toContinuousLinearMap (Currying.curry n u),
      Currying.curry_kernelRepresentative_ae n u] with k hk hr
    exact hk.trans ((Core.kernelRepresentative_physical n _).symm.trans hr)
  have he : Energy.physicalSector n
      (sectorAnnihilation ordinarySectorKernel (scalarSmearingKernel f) n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) •
        Analysis.L2.contraction volume f (Currying.ambientCurry n (sectorInclusion n u)) := by
    rw [Field.ordinarySectorAnnihilation_contraction]
    change J.toContinuousLinearMap (Analysis.L2.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • Currying.curry n u)) = _
    rw [Field.contraction_natural, map_smul, hJ, map_smul]
    rfl
  rw [he]
  filter_upwards [ambient_contraction_sections f n (sectorInclusion n u),
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ)
      (Analysis.L2.contraction volume f (Currying.ambientCurry n (sectorInclusion n u)))] with K hK hs
  refine ⟨hK.1, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, hK.2] using hs

end WeakCoupling.Fock
