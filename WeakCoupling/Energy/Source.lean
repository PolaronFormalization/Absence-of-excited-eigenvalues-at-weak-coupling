module

public import WeakCoupling.Analysis.Forms.Riesz
public import WeakCoupling.Analysis.L2.Weighted
public import WeakCoupling.Energy.OneParticle
public import WeakCoupling.Analysis.Measure.ShiftedWeights
public import WeakCoupling.Interaction.FormFactor

/-!
# The singular source as an energy-space functional

Dividing the singular form factor by the energy weight produces an L² vector and hence a
continuous functional on the energy space. The cutoff source functionals converge in
dual norm, with uniform bounds and quantitative tail estimates.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace WeakCoupling.Energy

def weightedSourceCoordinate (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) : Fock.OneParticleSpace :=
  hs.toLp (fun k => s k / (w k : ℂ))

theorem weightedSourceCoordinate_ae (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) :
    (weightedSourceCoordinate w s hs : Fock.Momentum → ℂ) =ᵐ[volume]
      (fun k => s k / (w k : ℂ)) := hs.coeFn_toLp

def weightedSourceLoad (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) :
    Analysis.Forms.ConjugateLoad (MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum)) :=
  (innerSLFlip ℂ (weightedSourceCoordinate w s hs)).comp
    MathPhys.WeightedL2.coordinates.toLinearIsometry.toContinuousLinearMap

theorem weightedSourceLoad_apply (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (f : MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum)) :
    weightedSourceLoad w s hs f =
      ⟪MathPhys.WeightedL2.coordinates f, weightedSourceCoordinate w s hs⟫_ℂ := rfl

theorem weightedSourceLoad_riesz (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) :
    Analysis.Forms.loadRiesz (weightedSourceLoad w s hs) =
      MathPhys.WeightedL2.coordinates.symm (weightedSourceCoordinate w s hs) := by
  apply Eq.symm
  apply Analysis.Forms.loadRiesz_unique
  intro f
  rw [weightedSourceLoad_apply]
  rfl

theorem weightedSourceLoad_norm (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) :
    ‖weightedSourceLoad w s hs‖ = ‖weightedSourceCoordinate w s hs‖ := by
  rw [← Analysis.Forms.loadRiesz_norm, weightedSourceLoad_riesz, LinearIsometryEquiv.norm_map]

theorem weightedSourceLoad_riesz_coordinate (w : Fock.Momentum → ℝ) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) :
    MathPhys.WeightedL2.coordinates (Analysis.Forms.loadRiesz (weightedSourceLoad w s hs)) =
      weightedSourceCoordinate w s hs := by
  rw [weightedSourceLoad_riesz, LinearIsometryEquiv.apply_symm_apply]

theorem weightedSource_pairing_ae (w : Fock.Momentum → ℝ) (hw : Measurable w)
    (hw1 : ∀ k, 1 ≤ w k) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (f : MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum)) :
    (fun k => (starRingEnd ℂ) (MathPhys.WeightedL2.embedding hw hw1 f k) * s k) =ᵐ[volume]
      (fun k => ⟪MathPhys.WeightedL2.coordinates f k, weightedSourceCoordinate w s hs k⟫_ℂ) := by
  filter_upwards [MathPhys.WeightedL2.product_embedding_ae hw hw1 f,
    weightedSourceCoordinate_ae w s hs] with k hf hk
  rw [RCLike.inner_apply', hk, ← hf]
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
  have hne : (w k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hw1 k)))
  field_simp [hne]

theorem weightedSource_pairing_integrable (w : Fock.Momentum → ℝ) (hw : Measurable w)
    (hw1 : ∀ k, 1 ≤ w k) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (f : MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum)) :
    Integrable (fun k => (starRingEnd ℂ) (MathPhys.WeightedL2.embedding hw hw1 f k) * s k) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (MathPhys.WeightedL2.coordinates f) (weightedSourceCoordinate w s hs)).congr
    (weightedSource_pairing_ae w hw hw1 s hs f).symm

theorem weightedSourceLoad_integral (w : Fock.Momentum → ℝ) (hw : Measurable w)
    (hw1 : ∀ k, 1 ≤ w k) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (f : MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum)) :
    weightedSourceLoad w s hs f =
      ∫ k : Fock.Momentum, (starRingEnd ℂ) (MathPhys.WeightedL2.embedding hw hw1 f k) * s k := by
  rw [weightedSourceLoad_apply, L2.inner_def]
  exact integral_congr_ae (weightedSource_pairing_ae w hw hw1 s hs f).symm

theorem weightedSourceLoad_norm_sub (w : Fock.Momentum → ℝ) (s t : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (ht : MemLp (fun k => t k / (w k : ℂ)) 2 volume) :
    ‖weightedSourceLoad w s hs - weightedSourceLoad w t ht‖ =
      ‖weightedSourceCoordinate w s hs - weightedSourceCoordinate w t ht‖ := by
  have hsub := (Analysis.Forms.loadRieszLinearIsometry
    (V := MathPhys.WeightedL2 ℂ w (volume : Measure Fock.Momentum))).map_sub
      (weightedSourceLoad w s hs) (weightedSourceLoad w t ht)
  change Analysis.Forms.loadRiesz (weightedSourceLoad w s hs - weightedSourceLoad w t ht) =
    Analysis.Forms.loadRiesz (weightedSourceLoad w s hs) - Analysis.Forms.loadRiesz (weightedSourceLoad w t ht) at hsub
  rw [← Analysis.Forms.loadRiesz_norm, hsub, weightedSourceLoad_riesz, weightedSourceLoad_riesz]
  rfl

theorem weightedSourceLoad_tendsto {ι : Type*} {l : Filter ι}
    (w : Fock.Momentum → ℝ) (s : ι → Fock.Momentum → ℂ) (t : Fock.Momentum → ℂ)
    (hs : ∀ i, MemLp (fun k => s i k / (w k : ℂ)) 2 volume)
    (ht : MemLp (fun k => t k / (w k : ℂ)) 2 volume)
    (h : Tendsto (fun i => weightedSourceCoordinate w (s i) (hs i)) l
      (𝓝 (weightedSourceCoordinate w t ht))) :
    Tendsto (fun i => weightedSourceLoad w (s i) (hs i)) l (𝓝 (weightedSourceLoad w t ht)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [weightedSourceLoad_norm_sub] using tendsto_iff_norm_sub_tendsto_zero.mp h

/-- The source's exact squared-error dominated-convergence criterion, on the
already constructed L² classes. Its majorant is an integrable real function. -/
theorem weightedSourceLoad_tendsto_dominated (w : Fock.Momentum → ℝ)
    (s : ℕ → Fock.Momentum → ℂ) (t : Fock.Momentum → ℂ)
    (hs : ∀ n, MemLp (fun k => s n k / (w k : ℂ)) 2 volume)
    (ht : MemLp (fun k => t k / (w k : ℂ)) 2 volume)
    (hl : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Tendsto (fun n => s n k / (w k : ℂ)) atTop (𝓝 (t k / (w k : ℂ))))
    (M : Fock.Momentum → ℝ) (hM : Integrable M volume)
    (hb : ∀ n, ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖(s n k - t k) / (w k : ℂ)‖ ^ 2 ≤ M k) :
    Tendsto (fun n => weightedSourceLoad w (s n) (hs n)) atTop (𝓝 (weightedSourceLoad w t ht)) := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun k => ‖s n k / (w k : ℂ) - t k / (w k : ℂ)‖ ^ 2) volume :=
    ((hs n).aestronglyMeasurable.sub ht.aestronglyMeasurable).norm.pow (2 : ℕ)
  have hbound (n : ℕ) : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖‖s n k / (w k : ℂ) - t k / (w k : ℂ)‖ ^ 2‖ ≤ M k := by
    filter_upwards [hb n] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sub_div] using hk
  have hpoint : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Tendsto (fun n => ‖s n k / (w k : ℂ) - t k / (w k : ℂ)‖ ^ 2) atTop (𝓝 0) := by
    filter_upwards [hl] with k hk
    simpa using ((hk.sub_const (t k / (w k : ℂ))).norm.pow (2 : ℕ))
  have hi := tendsto_integral_of_dominated_convergence M hm hM hbound hpoint
  have hnormsq : Tendsto (fun n =>
      ‖weightedSourceCoordinate w (s n) (hs n) - weightedSourceCoordinate w t ht‖ ^ 2)
        atTop (𝓝 0) := by
    simpa only [weightedSourceCoordinate, Analysis.l2_class_sub_norm_sq (𝕜 := ℂ), integral_zero]
      using hi
  have hnorm : Tendsto (fun n =>
      ‖weightedSourceCoordinate w (s n) (hs n) - weightedSourceCoordinate w t ht‖)
        atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hnormsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  apply weightedSourceLoad_tendsto w s t hs ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Approximate quotient membership follows from the source's squared-error
majorant; it need not be assumed as an additional analytical hypothesis. -/
theorem weightedSource_approximants_memLp_dominated (w : Fock.Momentum → ℝ) (hw : Measurable w)
    (s : ℕ → Fock.Momentum → ℂ) (hsm : ∀ n, Measurable (s n)) (t : Fock.Momentum → ℂ)
    (ht : MemLp (fun k => t k / (w k : ℂ)) 2 volume)
    (M : Fock.Momentum → ℝ) (hM : Integrable M volume)
    (hb : ∀ n, ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖(s n k - t k) / (w k : ℂ)‖ ^ 2 ≤ M k) :
    ∀ n, MemLp (fun k => s n k / (w k : ℂ)) 2 volume := by
  intro n
  have hm : AEStronglyMeasurable (fun k : Fock.Momentum => s n k / (w k : ℂ)) volume :=
    ((hsm n).div (Complex.continuous_ofReal.measurable.comp hw)).aestronglyMeasurable
  have he : AEStronglyMeasurable
      (fun k : Fock.Momentum => s n k / (w k : ℂ) - t k / (w k : ℂ)) volume :=
    hm.sub ht.aestronglyMeasurable
  have hi : Integrable (fun k : Fock.Momentum => ‖s n k / (w k : ℂ) - t k / (w k : ℂ)‖ ^ 2) volume :=
    hM.mono' (he.norm.pow (2 : ℕ)) ((hb n).mono (fun k hk => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simpa only [sub_div] using hk))
  have heLp := (memLp_two_iff_integrable_sq_norm he).mpr hi
  apply (heLp.add ht).ae_eq
  exact Eventually.of_forall (fun k => sub_add_cancel (s n k / (w k : ℂ)) (t k / (w k : ℂ)))

theorem weightedSourceLoad_tendsto_of_dominated (w : Fock.Momentum → ℝ) (hw : Measurable w)
    (s : ℕ → Fock.Momentum → ℂ) (hsm : ∀ n, Measurable (s n)) (t : Fock.Momentum → ℂ)
    (ht : MemLp (fun k => t k / (w k : ℂ)) 2 volume)
    (hl : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Tendsto (fun n => s n k / (w k : ℂ)) atTop (𝓝 (t k / (w k : ℂ))))
    (M : Fock.Momentum → ℝ) (hM : Integrable M volume)
    (hb : ∀ n, ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      ‖(s n k - t k) / (w k : ℂ)‖ ^ 2 ≤ M k) :
    ∃ hs : ∀ n, MemLp (fun k => s n k / (w k : ℂ)) 2 volume,
      Tendsto (fun n => weightedSourceLoad w (s n) (hs n)) atTop (𝓝 (weightedSourceLoad w t ht)) := by
  let hs := weightedSource_approximants_memLp_dominated w hw s hsm t ht M hM hb
  exact ⟨hs, weightedSourceLoad_tendsto_dominated w s t hs ht hl M hM hb⟩

theorem weightedSource_factor_memLp (w : Fock.Momentum → ℝ) (s b : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume) (hb : Measurable b)
    {B : ℝ} (hB : ∀ k, ‖b k‖ ≤ B) :
    MemLp (fun k => (b k * s k) / (w k : ℂ)) 2 volume := by
  have hm : MemLp (fun k => b k * (s k / (w k : ℂ))) 2 volume :=
    hs.of_le_mul (c := B) (hb.aestronglyMeasurable.mul hs.aestronglyMeasurable)
      (Eventually.of_forall (fun k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)))
  have he : (fun k : Fock.Momentum => (b k * s k) / (w k : ℂ)) =
      (fun k : Fock.Momentum => b k * (s k / (w k : ℂ))) := by funext k; ring
  rw [he]
  exact hm

theorem weightedSourceCoordinate_factor (w : Fock.Momentum → ℝ) (s b : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (hbs : MemLp (fun k => (b k * s k) / (w k : ℂ)) 2 volume)
    (hb : Measurable b) {B : ℝ} (hB : ∀ k, ‖b k‖ ≤ B) :
    weightedSourceCoordinate w (fun k => b k * s k) hbs =
      MathPhys.L2.boundedMultiplier b hb (Eventually.of_forall hB) (weightedSourceCoordinate w s hs) := by
  apply Lp.ext
  filter_upwards [weightedSourceCoordinate_ae w (fun k => b k * s k) hbs,
    weightedSourceCoordinate_ae w s hs,
    MathPhys.L2.boundedMultiplier_ae b hb (Eventually.of_forall hB) (weightedSourceCoordinate w s hs)]
      with k hnew hold hmul
  rw [hnew, ← hmul, hold]
  change (b k * s k) / (w k : ℂ) = b k * (s k / (w k : ℂ))
  ring

theorem weightedSource_factor_norm (w : Fock.Momentum → ℝ) (s b : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (w k : ℂ)) 2 volume)
    (hbs : MemLp (fun k => (b k * s k) / (w k : ℂ)) 2 volume)
    (hb : Measurable b) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k, ‖b k‖ ≤ B) :
    ‖weightedSourceLoad w (fun k => b k * s k) hbs‖ ≤ B * ‖weightedSourceLoad w s hs‖ := by
  rw [weightedSourceLoad_norm, weightedSourceLoad_norm, weightedSourceCoordinate_factor w s b hs hbs hb hB]
  let A : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
    MathPhys.L2.boundedMultiplier b hb (Eventually.of_forall hB)
  let q : Fock.OneParticleSpace := weightedSourceCoordinate w s hs
  have hA : ‖A‖ ≤ B := MathPhys.L2.boundedMultiplier_opNorm_le b hb hB0 (Eventually.of_forall hB)
  exact (A.le_opNorm q).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg q))

/-- The full Fock load uses the physical one-particle projection. -/
def fockWeightedSourceLoad (P : Fock.Momentum) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (oneParticleWeight P k : ℂ)) 2 volume) :
    Analysis.Forms.ConjugateLoad (EnergySpace P) :=
  (weightedSourceLoad (oneParticleWeight P) s hs).comp (oneParticleProjection P)

/-- The isolated norm is an upper bound here, not an asserted equality with
the dual norm for the inherited Fock graph structure. -/
theorem fockWeightedSourceLoad_norm_le (P : Fock.Momentum) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (oneParticleWeight P k : ℂ)) 2 volume) :
    ‖fockWeightedSourceLoad P s hs‖ ≤ ‖weightedSourceLoad (oneParticleWeight P) s hs‖ := by
  let F : Analysis.Forms.ConjugateLoad (OneParticleSpace P) := weightedSourceLoad (oneParticleWeight P) s hs
  change ‖fockWeightedSourceLoad P s hs‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro x
  change ‖F (oneParticleProjection P x)‖ ≤ _
  exact (F.le_opNorm (oneParticleProjection P x)).trans
    (mul_le_mul_of_nonneg_left (oneParticleProjection_norm_le P x) (norm_nonneg F))

theorem fockWeightedSourceLoad_pairing_integrable (P : Fock.Momentum) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (oneParticleWeight P k : ℂ)) 2 volume)
    (x : EnergySpace P) :
    Integrable (fun k => (starRingEnd ℂ) (Fock.oneParticleExtraction (embedding P x) k) * s k) volume := by
  have h := weightedSource_pairing_integrable (oneParticleWeight P)
    (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P) s hs
    (oneParticleProjection P x)
  change Integrable (fun k => (starRingEnd ℂ)
    (oneParticleEmbedding P (oneParticleProjection P x) k) * s k) volume at h
  rw [oneParticleProjection_intertwines] at h
  exact h

theorem fockWeightedSourceLoad_integral (P : Fock.Momentum) (s : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (oneParticleWeight P k : ℂ)) 2 volume)
    (x : EnergySpace P) :
    fockWeightedSourceLoad P s hs x =
      ∫ k : Fock.Momentum, (starRingEnd ℂ) (Fock.oneParticleExtraction (embedding P x) k) * s k := by
  change weightedSourceLoad (oneParticleWeight P) s hs (oneParticleProjection P x) = _
  rw [weightedSourceLoad_integral (oneParticleWeight P)
    (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P)]
  change (∫ k : Fock.Momentum, (starRingEnd ℂ)
    (oneParticleEmbedding P (oneParticleProjection P x) k) * s k) = _
  rw [oneParticleProjection_intertwines]

theorem source_quotient_norm_sq (g : ℝ) (P k : Fock.Momentum) :
    ‖(Froehlich.Signed.formFactor g k : ℂ) / (oneParticleWeight P k : ℂ)‖ ^ 2 =
      g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) k := by
  simp only [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [oneParticleWeight, Real.sq_sqrt (by positivity)]
  simp only [Froehlich.Signed.formFactor, Analysis.Measure.shiftedSourceDensity, sub_eq_add_neg,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem source_quotient_memLp (g : ℝ) (P : Fock.Momentum) :
    MemLp (fun k => (Froehlich.Signed.formFactor g k : ℂ) / (oneParticleWeight P k : ℂ)) 2 volume := by
  have hm : Measurable (fun k : Fock.Momentum => (Froehlich.Signed.formFactor g k : ℂ) /
      (oneParticleWeight P k : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (Interaction.formFactor_measurable g)).div
      (Complex.continuous_ofReal.measurable.comp (oneParticleWeight_measurable P))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  obtain ⟨Cv, hCv, hsource⟩ := Analysis.Measure.shiftedSourceDensity_uniform
  have hi := (hsource (-P)).1.const_mul (g ^ 2)
  have he : (fun k : Fock.Momentum =>
      ‖(Froehlich.Signed.formFactor g k : ℂ) / (oneParticleWeight P k : ℂ)‖ ^ 2) =
        (fun k => g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) k) := funext (source_quotient_norm_sq g P)
  rw [he]
  exact hi

def oneParticleSourceLoad (g : ℝ) (P : Fock.Momentum) : Analysis.Forms.ConjugateLoad (OneParticleSpace P) :=
  weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
    (source_quotient_memLp g P)

def sourceLoad (g : ℝ) (P : Fock.Momentum) : Analysis.Forms.ConjugateLoad (EnergySpace P) :=
  fockWeightedSourceLoad P (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (source_quotient_memLp g P)

theorem sourceCoordinate_norm_sq (g : ℝ) (P : Fock.Momentum) :
    ‖weightedSourceCoordinate (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
      (source_quotient_memLp g P)‖ ^ 2 =
        g ^ 2 * ∫ k : Fock.Momentum, Analysis.Measure.shiftedSourceDensity (-P) k := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ k : Fock.Momentum, g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) k := by
      apply integral_congr_ae
      filter_upwards [weightedSourceCoordinate_ae (oneParticleWeight P)
        (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (source_quotient_memLp g P)] with k hk
      rw [hk]
      exact source_quotient_norm_sq g P k
    _ = _ := integral_const_mul _ _

theorem sourceLoad_integral (g : ℝ) (P : Fock.Momentum) (x : EnergySpace P) :
    sourceLoad g P x = ∫ k : Fock.Momentum,
      (starRingEnd ℂ) (Fock.oneParticleExtraction (embedding P x) k) * (Froehlich.Signed.formFactor g k : ℂ) :=
  fockWeightedSourceLoad_integral P _ _ x

theorem sourceLoads_uniform_bound : ∃ Cv : ℝ, 0 < Cv ∧ ∀ (g : ℝ) (P : Fock.Momentum),
    ‖oneParticleSourceLoad g P‖ ^ 2 ≤ Cv * g ^ 2 ∧
      ‖sourceLoad g P‖ ^ 2 ≤ Cv * g ^ 2 := by
  obtain ⟨Cv, hCv, hsource⟩ := Analysis.Measure.shiftedSourceDensity_uniform
  refine ⟨Cv, hCv, fun g P => ?_⟩
  have hi : ‖oneParticleSourceLoad g P‖ ^ 2 ≤ Cv * g ^ 2 := by
    change ‖weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
      (source_quotient_memLp g P)‖ ^ 2 ≤ _
    rw [weightedSourceLoad_norm, sourceCoordinate_norm_sq]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hsource (-P)).2 (sq_nonneg g)
  have hf : ‖sourceLoad g P‖ ≤ ‖oneParticleSourceLoad g P‖ :=
    fockWeightedSourceLoad_norm_le P _ _
  exact ⟨hi, ((sq_le_sq₀ (norm_nonneg (sourceLoad g P))
    (norm_nonneg (oneParticleSourceLoad g P))).mpr hf).trans hi⟩

theorem cutoffSource_quotient_memLp (g Λ : ℝ) (P : Fock.Momentum) :
    MemLp (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ) / (oneParticleWeight P k : ℂ)) 2 volume := by
  have hcut : Measurable (Froehlich.Signed.cutoffFormFactor g Λ) := by
    unfold Froehlich.Signed.cutoffFormFactor
    exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
      (Interaction.formFactor_measurable g) measurable_const
  have hm : Measurable (fun k : Fock.Momentum => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ) /
      (oneParticleWeight P k : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp hcut).div
      (Complex.continuous_ofReal.measurable.comp (oneParticleWeight_measurable P))
  apply (source_quotient_memLp g P).of_le hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro k
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [Froehlich.Signed.cutoffFormFactor, ite_eq_left hk]
    exact le_refl _
  · simp only [Froehlich.Signed.cutoffFormFactor, ite_eq_right hk, Complex.ofReal_zero, zero_div, norm_zero]
    exact norm_nonneg _

/-- The new cutoff coordinate is the reciprocal-weight image of the 
closed-ball cutoff L² class. -/
theorem cutoffSourceCoordinate_eq_cutoffClass (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) :
    weightedSourceCoordinate (oneParticleWeight P) (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ))
      (cutoffSource_quotient_memLp g Λ P) =
        oneParticleEmbedding P
          (MathPhys.WeightedL2.coordinates.symm (Interaction.cutoffFormFactorL2 g Λ hΛ)) := by
  apply Lp.ext
  have he := MathPhys.WeightedL2.embedding_ae (oneParticleWeight_measurable P)
    (oneParticleWeight_ge_one P)
    (MathPhys.WeightedL2.coordinates.symm (Interaction.cutoffFormFactorL2 g Λ hΛ))
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  filter_upwards [weightedSourceCoordinate_ae (oneParticleWeight P)
    (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)) (cutoffSource_quotient_memLp g Λ P),
    he, Interaction.cutoffFormFactorL2_ae g Λ hΛ] with k hq he hc
  change (((oneParticleWeight P k)⁻¹ : ℝ) : ℂ) • Interaction.cutoffFormFactorL2 g Λ hΛ k =
    oneParticleEmbedding P (MathPhys.WeightedL2.coordinates.symm (Interaction.cutoffFormFactorL2 g Λ hΛ)) k at he
  rw [hq, ← he, hc]
  simp only [smul_eq_mul, Complex.ofReal_inv, div_eq_mul_inv]
  ring

def oneParticleCutoffSourceLoad (g : ℝ) (P : Fock.Momentum) (Λ : ℝ) :
    Analysis.Forms.ConjugateLoad (OneParticleSpace P) :=
  weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ))
    (cutoffSource_quotient_memLp g Λ P)

def cutoffSourceLoad (g : ℝ) (P : Fock.Momentum) (Λ : ℝ) : Analysis.Forms.ConjugateLoad (EnergySpace P) :=
  fockWeightedSourceLoad P (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ)) (cutoffSource_quotient_memLp g Λ P)

theorem fockWeightedSourceLoad_norm_sub_le (P : Fock.Momentum) (s t : Fock.Momentum → ℂ)
    (hs : MemLp (fun k => s k / (oneParticleWeight P k : ℂ)) 2 volume)
    (ht : MemLp (fun k => t k / (oneParticleWeight P k : ℂ)) 2 volume) :
    ‖fockWeightedSourceLoad P s hs - fockWeightedSourceLoad P t ht‖ ≤
      ‖weightedSourceLoad (oneParticleWeight P) s hs - weightedSourceLoad (oneParticleWeight P) t ht‖ := by
  let F : Analysis.Forms.ConjugateLoad (OneParticleSpace P) :=
    weightedSourceLoad (oneParticleWeight P) s hs - weightedSourceLoad (oneParticleWeight P) t ht
  change ‖fockWeightedSourceLoad P s hs - fockWeightedSourceLoad P t ht‖ ≤ ‖F‖
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F)
  intro x
  change ‖F (oneParticleProjection P x)‖ ≤ _
  exact (F.le_opNorm (oneParticleProjection P x)).trans
    (mul_le_mul_of_nonneg_left (oneParticleProjection_norm_le P x) (norm_nonneg F))

theorem cutoffSourceCoordinate_error_norm_sq (g Λ : ℝ) (P : Fock.Momentum) :
    ‖weightedSourceCoordinate (oneParticleWeight P) (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ))
      (cutoffSource_quotient_memLp g Λ P) -
      weightedSourceCoordinate (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
        (source_quotient_memLp g P)‖ ^ 2 =
      g ^ 2 * ∫ k : Fock.Momentum in {k | Λ < ‖k‖}, Analysis.Measure.shiftedSourceDensity (-P) k := by
  rw [weightedSourceCoordinate, weightedSourceCoordinate, Analysis.l2_class_sub_norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ k : Fock.Momentum, {k | Λ < ‖k‖}.indicator (fun k => g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) k) k := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro k
      change ‖(Froehlich.Signed.cutoffFormFactor g Λ k : ℂ) / (oneParticleWeight P k : ℂ) -
        (Froehlich.Signed.formFactor g k : ℂ) / (oneParticleWeight P k : ℂ)‖ ^ 2 =
          {q : Fock.Momentum | Λ < ‖q‖}.indicator (fun q => g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) q) k
      by_cases hk : ‖k‖ ≤ Λ
      · rw [Froehlich.Signed.cutoffFormFactor, ite_eq_left hk, Set.indicator_of_notMem (not_lt_of_ge hk)]
        simp
      · rw [Froehlich.Signed.cutoffFormFactor, ite_eq_right hk, Complex.ofReal_zero, zero_div, zero_sub, norm_neg,
          Set.indicator_of_mem (lt_of_not_ge hk)]
        exact source_quotient_norm_sq g P k
    _ = ∫ k : Fock.Momentum in {k | Λ < ‖k‖}, g ^ 2 * Analysis.Measure.shiftedSourceDensity (-P) k :=
      integral_indicator (measurableSet_lt measurable_const measurable_norm)
    _ = _ := integral_const_mul _ _

theorem oneParticleCutoffSourceLoad_error_sq (g R Λ : ℝ) (P : Fock.Momentum)
    (hP : ‖P‖ ≤ R) (hΛ : max 1 (2 * R) ≤ Λ) :
    ‖oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P‖ ^ 2 ≤
      56 * Analysis.Measure.unitBallVolume * g ^ 2 / Λ := by
  change ‖weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ))
    (cutoffSource_quotient_memLp g Λ P) -
    weightedSourceLoad (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
    (source_quotient_memLp g P)‖ ^ 2 ≤ _
  rw [weightedSourceLoad_norm_sub, cutoffSourceCoordinate_error_norm_sq]
  have ht := (Analysis.Measure.shiftedSourceDensity_tail R (-P) (by simpa only [norm_neg] using hP) Λ hΛ).2
  calc
    _ ≤ g ^ 2 * (56 * Analysis.Measure.unitBallVolume / Λ) := mul_le_mul_of_nonneg_left ht (sq_nonneg g)
    _ = _ := by ring

theorem cutoffSourceLoad_error_sq (g R Λ : ℝ) (P : Fock.Momentum)
    (hP : ‖P‖ ≤ R) (hΛ : max 1 (2 * R) ≤ Λ) :
    ‖cutoffSourceLoad g P Λ - sourceLoad g P‖ ^ 2 ≤
      56 * Analysis.Measure.unitBallVolume * g ^ 2 / Λ := by
  have h : ‖cutoffSourceLoad g P Λ - sourceLoad g P‖ ≤
      ‖oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P‖ :=
    fockWeightedSourceLoad_norm_sub_le P _ _ _ _
  exact ((sq_le_sq₀ (norm_nonneg (cutoffSourceLoad g P Λ - sourceLoad g P))
    (norm_nonneg (oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P))).mpr h).trans
      (oneParticleCutoffSourceLoad_error_sq g R Λ P hP hΛ)

theorem cutoffSourceLoad_error (g R Λ : ℝ) (P : Fock.Momentum)
    (hP : ‖P‖ ≤ R) (hΛ : max 1 (2 * R) ≤ Λ) :
    ‖cutoffSourceLoad g P Λ - sourceLoad g P‖ ≤
      Real.sqrt (56 * Analysis.Measure.unitBallVolume) * |g| / Real.sqrt Λ := by
  have h := Real.sqrt_le_sqrt (cutoffSourceLoad_error_sq g R Λ P hP hΛ)
  have hc : 0 ≤ 56 * Analysis.Measure.unitBallVolume := mul_nonneg (by norm_num) Analysis.Measure.unitBallVolume_pos.le
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_div (mul_nonneg hc (sq_nonneg g)),
    Real.sqrt_mul hc, Real.sqrt_sq_eq_abs] using h

theorem oneParticleCutoffSourceLoad_tendsto (g : ℝ) (P : Fock.Momentum) :
    Tendsto (oneParticleCutoffSourceLoad g P) atTop (𝓝 (oneParticleSourceLoad g P)) := by
  have hbound : ∀ᶠ Λ : ℝ in atTop,
      ‖oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P‖ ^ 2 ≤
        (56 * Analysis.Measure.unitBallVolume * g ^ 2) / Λ :=
    (eventually_ge_atTop (max 1 (2 * ‖P‖))).mono
      (fun Λ hΛ => oneParticleCutoffSourceLoad_error_sq g ‖P‖ Λ P le_rfl hΛ)
  have hlim : Tendsto (fun Λ : ℝ => (56 * Analysis.Measure.unitBallVolume * g ^ 2) / Λ)
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun Λ : ℝ => Λ⁻¹) atTop (𝓝 0)).const_mul
        (56 * Analysis.Measure.unitBallVolume * g ^ 2))
  have hsq := squeeze_zero' (Eventually.of_forall (fun Λ : ℝ =>
    sq_nonneg ‖oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P‖)) hbound hlim
  have hn : Tendsto (fun Λ : ℝ => ‖oneParticleCutoffSourceLoad g P Λ - oneParticleSourceLoad g P‖)
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

theorem cutoffSourceLoad_tendsto (g : ℝ) (P : Fock.Momentum) :
    Tendsto (cutoffSourceLoad g P) atTop (𝓝 (sourceLoad g P)) := by
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp (oneParticleCutoffSourceLoad_tendsto g P)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun Λ : ℝ => norm_nonneg (cutoffSourceLoad g P Λ - sourceLoad g P)) _ hn
  intro Λ
  exact fockWeightedSourceLoad_norm_sub_le P _ _ _ _

theorem source_factor_memLp (g : ℝ) (P : Fock.Momentum) (b : Fock.Momentum → ℂ)
    (hb : Measurable b) {B : ℝ} (hB : ∀ k, ‖b k‖ ≤ B) :
    MemLp (fun k => (b k * (Froehlich.Signed.formFactor g k : ℂ)) / (oneParticleWeight P k : ℂ)) 2 volume :=
  weightedSource_factor_memLp (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ)) b
    (source_quotient_memLp g P) hb hB

def factoredSourceLoad (g : ℝ) (P : Fock.Momentum) (b : Fock.Momentum → ℂ)
    (hb : Measurable b) {B : ℝ} (hB : ∀ k, ‖b k‖ ≤ B) : Analysis.Forms.ConjugateLoad (EnergySpace P) :=
  fockWeightedSourceLoad P (fun k => b k * (Froehlich.Signed.formFactor g k : ℂ))
    (source_factor_memLp g P b hb hB)

theorem factoredSourceLoad_norm_le (g : ℝ) (P : Fock.Momentum) (b : Fock.Momentum → ℂ)
    (hb : Measurable b) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ k, ‖b k‖ ≤ B) :
    ‖factoredSourceLoad g P b hb hB‖ ≤ B * ‖oneParticleSourceLoad g P‖ := by
  apply (fockWeightedSourceLoad_norm_le P (fun k => b k * (Froehlich.Signed.formFactor g k : ℂ))
    (source_factor_memLp g P b hb hB)).trans
  exact weightedSource_factor_norm (oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ)) b
    (source_quotient_memLp g P) (source_factor_memLp g P b hb hB) hb hB0 hB

end WeakCoupling.Energy
