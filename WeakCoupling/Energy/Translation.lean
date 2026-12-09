module

public import WeakCoupling.Energy.Source
public import WeakCoupling.Analysis.Forms.Coordinates
public import WeakCoupling.Analysis.L2.Translation

/-!
# Momentum translation of the source functional

Momentum translation identifies the isolated one-particle energy space at total momentum
P with the space at zero. The translated source functional has an explicit integral
formula, and its norm bounds and positivity are preserved.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace WeakCoupling.Energy

theorem translation_inverse (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    MathPhys.L2.translation (-P) (MathPhys.L2.translation P f) = f := by
  apply Lp.ext
  have hi := (measurePreserving_sub_right (volume : Measure Fock.Momentum) (-P)).quasiMeasurePreserving.ae
    (Analysis.translation_ae P f)
  filter_upwards [Analysis.translation_ae (-P) (MathPhys.L2.translation P f), hi] with q ho hi
  rw [ho, hi]
  simp only [sub_neg_eq_add, add_sub_cancel_right]

/-- The exact source convention `τ_P f(q)=f(q+P)`. -/
def momentumTranslation (P : Fock.Momentum) : Fock.OneParticleSpace ≃ₗᵢ[ℂ] Fock.OneParticleSpace :=
  LinearIsometryEquiv.ofSurjective (MathPhys.L2.translation (-P)) (by
    intro f
    exact ⟨MathPhys.L2.translation P f, translation_inverse P f⟩)

theorem momentumTranslation_ae (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    momentumTranslation P f =ᵐ[volume] (fun q => f (q + P)) := by
  change MathPhys.L2.translation (-P) f =ᵐ[volume] _
  simpa only [sub_neg_eq_add] using Analysis.translation_ae (-P) f

theorem momentumTranslation_symm_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    (momentumTranslation P).symm f = MathPhys.L2.translation P f := by
  apply (momentumTranslation P).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (translation_inverse P f).symm

def isolatedEnergyCoordinates (P : Fock.Momentum) : OneParticleSpace P ≃ₗᵢ[ℂ] Fock.OneParticleSpace :=
  MathPhys.WeightedL2.coordinates (H := ℂ) (w := oneParticleWeight P)
    (μ := (volume : Measure Fock.Momentum))

/-- Isometry from the isolated graph norm at P onto that at zero. -/
def translation (P : Fock.Momentum) : OneParticleSpace P ≃ₗᵢ[ℂ] OneParticleSpace 0 :=
  ((isolatedEnergyCoordinates P).trans (momentumTranslation P)).trans (isolatedEnergyCoordinates 0).symm

theorem translation_coordinates (P : Fock.Momentum) (f : OneParticleSpace P) :
    isolatedEnergyCoordinates 0 (translation P f) =
      momentumTranslation P (isolatedEnergyCoordinates P f) := rfl

theorem oneParticleWeight_translation (P q : Fock.Momentum) :
    oneParticleWeight P (q + P) = oneParticleWeight 0 q := by
  simp only [oneParticleWeight, add_sub_cancel_right, sub_zero]

theorem translation_intertwines (P : Fock.Momentum) (f : OneParticleSpace P) :
    oneParticleEmbedding 0 (translation P f) =
      momentumTranslation P (oneParticleEmbedding P f) := by
  apply Lp.ext
  have h0 := MathPhys.WeightedL2.embedding_ae (oneParticleWeight_measurable 0)
    (oneParticleWeight_ge_one 0) (translation P f)
  have hs := (Analysis.Measure.space_translation_preserving P).quasiMeasurePreserving.ae
    (MathPhys.WeightedL2.embedding_ae (oneParticleWeight_measurable P)
      (oneParticleWeight_ge_one P) f)
  filter_upwards [h0, hs, momentumTranslation_ae P (isolatedEnergyCoordinates P f),
    momentumTranslation_ae P (oneParticleEmbedding P f)] with q h0 hs hc hp
  change (((oneParticleWeight 0 q)⁻¹ : ℝ) : ℂ) •
    momentumTranslation P (isolatedEnergyCoordinates P f) q =
      oneParticleEmbedding 0 (translation P f) q at h0
  change (((oneParticleWeight P (q + P))⁻¹ : ℝ) : ℂ) •
    isolatedEnergyCoordinates P f (q + P) = oneParticleEmbedding P f (q + P) at hs
  rw [hp, ← hs, ← h0, hc, oneParticleWeight_translation]

theorem translation_symm_intertwines (P : Fock.Momentum) (f : OneParticleSpace 0) :
    oneParticleEmbedding P ((translation P).symm f) =
      (momentumTranslation P).symm (oneParticleEmbedding 0 f) := by
  apply (momentumTranslation P).injective
  rw [← translation_intertwines, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem translation_norm (P : Fock.Momentum) (f : OneParticleSpace P) :
    ‖translation P f‖ = ‖f‖ := (translation P).norm_map f

def translatedSourceLoad (g : ℝ) (P : Fock.Momentum) : Analysis.Forms.ConjugateLoad (OneParticleSpace 0) :=
  (oneParticleSourceLoad g P).comp (translation P).symm.toLinearIsometry.toContinuousLinearMap

/-- The manuscript's linear source functional, distinguished from the weak
conjugate-linear load. -/
def translatedLinearSource (g : ℝ) (P : Fock.Momentum) : OneParticleSpace 0 →L[ℂ] ℂ :=
  Analysis.Forms.linearizedLoad (translatedSourceLoad g P)

theorem translatedSource_pairing_ae (g : ℝ) (P : Fock.Momentum) (f : OneParticleSpace 0) :
    (fun q => (starRingEnd ℂ) (MathPhys.L2.translation P (oneParticleEmbedding 0 f) (q + P)) *
      (Froehlich.Signed.formFactor g (q + P) : ℂ)) =ᵐ[volume]
        (fun q => (starRingEnd ℂ) (oneParticleEmbedding 0 f q) * (Froehlich.Signed.formFactor g (q + P) : ℂ)) := by
  have ht := (Analysis.Measure.space_translation_preserving P).quasiMeasurePreserving.ae
    (Analysis.translation_ae P (oneParticleEmbedding 0 f))
  filter_upwards [ht] with q hq
  simp only [add_sub_cancel_right] at hq
  rw [hq]

theorem translatedSourceLoad_integrable (g : ℝ) (P : Fock.Momentum) (f : OneParticleSpace 0) :
    Integrable (fun q => (starRingEnd ℂ) (oneParticleEmbedding 0 f q) *
      (Froehlich.Signed.formFactor g (q + P) : ℂ)) volume := by
  have hi := weightedSource_pairing_integrable (oneParticleWeight P)
    (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P)
    (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (source_quotient_memLp g P) ((translation P).symm f)
  change Integrable (fun k => (starRingEnd ℂ)
    (oneParticleEmbedding P ((translation P).symm f) k) * (Froehlich.Signed.formFactor g k : ℂ)) volume at hi
  rw [translation_symm_intertwines, momentumTranslation_symm_apply] at hi
  have ht := (Analysis.Measure.space_translation_preserving P).integrable_comp_of_integrable hi
  exact ht.congr (translatedSource_pairing_ae g P f)

theorem translatedSourceLoad_integral (g : ℝ) (P : Fock.Momentum) (f : OneParticleSpace 0) :
    translatedSourceLoad g P f = ∫ q : Fock.Momentum,
      (starRingEnd ℂ) (oneParticleEmbedding 0 f q) * (Froehlich.Signed.formFactor g (q + P) : ℂ) := by
  change weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
    (source_quotient_memLp g P) ((translation P).symm f) = _
  rw [weightedSourceLoad_integral (oneParticleWeight P)
    (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P)]
  change (∫ k : Fock.Momentum, (starRingEnd ℂ)
    (oneParticleEmbedding P ((translation P).symm f) k) * (Froehlich.Signed.formFactor g k : ℂ)) = _
  rw [translation_symm_intertwines, momentumTranslation_symm_apply]
  calc
    _ = ∫ q : Fock.Momentum, (starRingEnd ℂ) (MathPhys.L2.translation P (oneParticleEmbedding 0 f) (q + P)) *
        (Froehlich.Signed.formFactor g (q + P) : ℂ) :=
      (integral_add_right_eq_self (fun k => (starRingEnd ℂ)
        (MathPhys.L2.translation P (oneParticleEmbedding 0 f) k) * (Froehlich.Signed.formFactor g k : ℂ)) P).symm
    _ = _ := integral_congr_ae (translatedSource_pairing_ae g P f)

theorem translatedLinearSource_integral (g : ℝ) (P : Fock.Momentum) (f : OneParticleSpace 0) :
    translatedLinearSource g P f =
      ∫ q : Fock.Momentum, (Froehlich.Signed.formFactor g (q + P) : ℂ) * oneParticleEmbedding 0 f q := by
  change Analysis.Forms.linearizedLoad (translatedSourceLoad g P) f = _
  rw [Analysis.Forms.linearizedLoad_apply, translatedSourceLoad_integral, Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall (fun q => by
    change (starRingEnd ℂ) ((starRingEnd ℂ) (oneParticleEmbedding 0 f q) *
      (Froehlich.Signed.formFactor g (q + P) : ℂ)) =
        (Froehlich.Signed.formFactor g (q + P) : ℂ) * oneParticleEmbedding 0 f q
    rw [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, mul_comm])

theorem translatedLinearSource_integrable (g : ℝ) (P : Fock.Momentum) (f : OneParticleSpace 0) :
    Integrable (fun q => (Froehlich.Signed.formFactor g (q + P) : ℂ) * oneParticleEmbedding 0 f q) volume := by
  have hm : AEStronglyMeasurable
      (fun q => (Froehlich.Signed.formFactor g (q + P) : ℂ) * oneParticleEmbedding 0 f q) volume :=
    ((Complex.continuous_ofReal.measurable.comp
      ((Interaction.formFactor_measurable g).comp (measurable_id.add_const P))).aestronglyMeasurable).mul
        (Lp.memLp (oneParticleEmbedding 0 f)).aestronglyMeasurable
  apply (translatedSourceLoad_integrable g P f).mono hm
  exact Eventually.of_forall (fun q => by
    simp only [norm_mul, RCLike.norm_conj, mul_comm]
    exact le_rfl)

theorem translatedSourceLoad_norm_le (g : ℝ) (P : Fock.Momentum) :
    ‖translatedSourceLoad g P‖ ≤ ‖oneParticleSourceLoad g P‖ := by
  let F : Analysis.Forms.ConjugateLoad (OneParticleSpace P) := oneParticleSourceLoad g P
  change ‖translatedSourceLoad g P‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro f
  change ‖F ((translation P).symm f)‖ ≤ _
  simpa only [LinearIsometryEquiv.norm_map] using F.le_opNorm ((translation P).symm f)

theorem translatedLinearSource_norm_le (g : ℝ) (P : Fock.Momentum) :
    ‖translatedLinearSource g P‖ ≤ ‖translatedSourceLoad g P‖ := by
  let F : Analysis.Forms.ConjugateLoad (OneParticleSpace 0) := translatedSourceLoad g P
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro f
  change ‖Analysis.Forms.linearizedLoad F f‖ ≤ _
  rw [Analysis.Forms.linearizedLoad_apply, norm_star]
  exact F.le_opNorm f

theorem translatedSource_uniform_bound : ∃ Cv : ℝ, 0 < Cv ∧ ∀ (g : ℝ) (P : Fock.Momentum),
    ‖translatedSourceLoad g P‖ ^ 2 ≤ Cv * g ^ 2 ∧
      ‖translatedLinearSource g P‖ ^ 2 ≤ Cv * g ^ 2 := by
  obtain ⟨Cv, hCv, hb⟩ := sourceLoads_uniform_bound
  refine ⟨Cv, hCv, fun g P => ?_⟩
  have hc := translatedSourceLoad_norm_le g P
  have hl := (translatedLinearSource_norm_le g P).trans hc
  exact ⟨((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hc).trans (hb g P).1,
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl).trans (hb g P).1⟩

/-- Positivity is transported as a form on energy coordinates, applying the
inverse translation to both arguments. -/
theorem translation_nonnegative_iff (P : Fock.Momentum)
    (T : OneParticleSpace P →L[ℂ] OneParticleSpace P) :
    (∀ x, 0 ≤ (⟪x,T x⟫_ℂ).re) ↔
      ∀ y, 0 ≤ (⟪y,Analysis.Forms.transportFormOperator (translation P).symm.toLinearIsometry.toContinuousLinearMap T y⟫_ℂ).re := by
  constructor
  · intro h y
    rw [← Analysis.Forms.transportFormOperator_spec]
    exact h _
  · intro h x
    have hy := h (translation P x)
    rw [← Analysis.Forms.transportFormOperator_spec] at hy
    change 0 ≤ (⟪(translation P).symm (translation P x),
      T ((translation P).symm (translation P x))⟫_ℂ).re at hy
    rw [LinearIsometryEquiv.symm_apply_apply] at hy
    exact hy

end WeakCoupling.Energy
