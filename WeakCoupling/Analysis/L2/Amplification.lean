module

public import MathPhys
public import WeakCoupling.Analysis.L2.Indicators

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Amplification and partial contractions on L²

A bounded operator acts pointwise on a Bochner L² space, with the same norm bound and
compatible adjoint. Product-space unitaries, tensor embeddings, and partial contractions
are constructed with their almost-everywhere formulas.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Analysis.L2

section BoundedAmplification
variable {Y E F : Type*} [MeasurableSpace Y] (μ : Measure Y)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def amplify (T : E →L[ℂ] F) : Lp E 2 μ →L[ℂ] Lp F 2 μ := T.compLpL 2 μ
lemma amplify_ae (T : E →L[ℂ] F) (u : Lp E 2 μ) :
    amplify μ T u =ᵐ[μ] fun y => T (u y) := T.coeFn_compLp u
lemma amplify_norm_le (T : E →L[ℂ] F) : ‖amplify μ T‖ ≤ ‖T‖ := T.norm_compLpL_le

lemma amplify_indicator (T : E →L[ℂ] F) {A : Set Y} (hA : MeasurableSet A) (hf : μ A ≠ ∞) (v : E) :
    amplify μ T (indicatorConstLp 2 hA hf v) = indicatorConstLp 2 hA hf (T v) :=
  compLp_indicatorConst μ hA hf T v

variable [CompleteSpace E] [CompleteSpace F]

lemma amplify_adjoint (T : E →L[ℂ] F) : (amplify μ T).adjoint = amplify μ T.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u v
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [amplify_ae μ T.adjoint u,amplify_ae μ T v] with y hu hv
  rw [hu,hv]
  exact T.adjoint_inner_left (v y) (u y)
def amplificationLinear : (E →L[ℂ] F) →ₗ[ℂ] (Lp E 2 μ →L[ℂ] Lp F 2 μ) where
  toFun := amplify μ
  map_add' := ContinuousLinearMap.add_compLpL
  map_smul' := ContinuousLinearMap.smul_compLpL

end BoundedAmplification
section Contraction
variable {Z E : Type*} [MeasurableSpace Z] (ν : Measure Z)
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma normProduct_integrable (f : Lp ℂ 2 ν) (v : Lp E 2 ν) :
    Integrable (fun z => ‖f z‖*‖v z‖) ν :=
  (Lp.memLp f).norm.integrable_mul (Lp.memLp v).norm

omit [CompleteSpace E] in
lemma normProduct_integral_le (f : Lp ℂ 2 ν) (v : Lp E 2 ν) :
    (∫ z, ‖f z‖*‖v z‖ ∂ν) ≤ ‖f‖*‖v‖ := by
  have hf : MemLp (fun z => ‖f z‖) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp f).norm
  have hv : MemLp (fun z => ‖v z‖) (ENNReal.ofReal (2 : ℝ)) ν := by
    simpa only [ENNReal.ofReal_ofNat] using (Lp.memLp v).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff];norm_num)
    (Eventually.of_forall (fun z => norm_nonneg (f z)))
    (Eventually.of_forall (fun z => norm_nonneg (v z))) hf hv
  simp only [Real.rpow_two] at h
  rw [← MathPhys.L2.norm_sq (𝕜 := ℂ),← MathPhys.L2.norm_sq (𝕜 := ℂ)] at h
  simpa only [← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs,abs_norm] using h

omit [CompleteSpace E] in
lemma contraction_integrable (f : Lp ℂ 2 ν) (v : Lp E 2 ν) :
    Integrable (fun z => (starRingEnd ℂ) (f z) • v z) ν := by
  apply (normProduct_integrable ν f v).mono'
    ((Lp.memLp f).aestronglyMeasurable.star.smul (Lp.memLp v).aestronglyMeasurable)
  exact Eventually.of_forall (fun z => by
    change ‖star (f z) • v z‖ ≤ ‖f z‖*‖v z‖
    rw [norm_smul,norm_star])

def contractionValue (f : Lp ℂ 2 ν) (v : Lp E 2 ν) : E :=
  ∫ z, (starRingEnd ℂ) (f z) • v z ∂ν

omit [CompleteSpace E] in
lemma contractionValue_bound (f : Lp ℂ 2 ν) (v : Lp E 2 ν) :
    ‖contractionValue ν f v‖ ≤ ‖f‖*‖v‖ := by
  calc
    _ ≤ ∫ z, ‖(starRingEnd ℂ) (f z) • v z‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ z, ‖f z‖*‖v z‖ ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun z => by
        change ‖star (f z) • v z‖ = ‖f z‖*‖v z‖
        rw [norm_smul,norm_star])
    _ ≤ _ := normProduct_integral_le ν f v

omit [CompleteSpace E] in
lemma contractionValue_add (f : Lp ℂ 2 ν) (v w : Lp E 2 ν) :
    contractionValue ν f (v+w) = contractionValue ν f v+contractionValue ν f w := by
  unfold contractionValue
  calc
    _ = ∫ z, (starRingEnd ℂ) (f z) • v z+(starRingEnd ℂ) (f z) • w z ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add v w] with z hz
      rw [hz,Pi.add_apply,smul_add]
    _ = _ := integral_add (contraction_integrable ν f v) (contraction_integrable ν f w)

omit [CompleteSpace E] in
lemma contractionValue_smul (f : Lp ℂ 2 ν) (c : ℂ) (v : Lp E 2 ν) :
    contractionValue ν f (c • v) = c • contractionValue ν f v := by
  unfold contractionValue
  calc
    _ = ∫ z, c • ((starRingEnd ℂ) (f z) • v z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c v] with z hz
      rw [hz,Pi.smul_apply,smul_comm]
    _ = _ := integral_smul _ _

def contraction (f : Lp ℂ 2 ν) : Lp E 2 ν →L[ℂ] E :=
  ({toFun := contractionValue ν f,map_add' := contractionValue_add ν f,
    map_smul' := contractionValue_smul ν f} : Lp E 2 ν →ₗ[ℂ] E).mkContinuous ‖f‖ (contractionValue_bound ν f)

omit [CompleteSpace E] in
lemma contraction_norm (f : Lp ℂ 2 ν) : ‖contraction (E := E) ν f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (contractionValue_bound ν f)

omit [CompleteSpace E] in
lemma contractionValue_congr_ae (f : Lp ℂ 2 ν) (v : Lp E 2 ν)
    {f' : Z → ℂ} {v' : Z → E} (hf : f =ᵐ[ν] f') (hv : v =ᵐ[ν] v') :
    contractionValue ν f v = ∫ z, (starRingEnd ℂ) (f' z) • v' z ∂ν := by
  apply integral_congr_ae
  filter_upwards [hf,hv] with z hz hw
  rw [hz,hw]

def tensorEmbedding (f : Lp ℂ 2 ν) : E →L[ℂ] Lp E 2 ν :=
  (ContinuousLinearMap.compLpL₂ 2 ν
    ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).flip)).flip f

omit [CompleteSpace E] in
lemma tensorEmbedding_apply (f : Lp ℂ 2 ν) (e : E) :
    tensorEmbedding ν f e = (ContinuousLinearMap.toSpanSingleton ℂ e).compLp f := rfl

omit [CompleteSpace E] in
lemma tensorEmbedding_ae (f : Lp ℂ 2 ν) (e : E) :
    tensorEmbedding ν f e =ᵐ[ν] (fun z => f z • e) :=
  (ContinuousLinearMap.toSpanSingleton ℂ e).coeFn_compLp f

lemma contraction_pairing (f : Lp ℂ 2 ν) (e : E) (v : Lp E 2 ν) :
    ⟪e,contraction ν f v⟫_ℂ = ⟪tensorEmbedding ν f e,v⟫_ℂ := by
  change ⟪e,∫ z, (starRingEnd ℂ) (f z) • v z ∂ν⟫_ℂ = _
  rw [← integral_inner (contraction_integrable ν f v) e,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [tensorEmbedding_ae ν f e] with z hz
  rw [hz,inner_smul_right,inner_smul_left]

end Contraction
section ProductSimple
variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

def simpleProductRep (s : SimpleFunc Y (Lp E 2 ν)) : Y × Z → E := fun p => s p.1 p.2

omit [InnerProductSpace ℂ E] [CompleteSpace E] [SigmaFinite ν] in
omit [SigmaFinite μ] in

def simpleProductClass (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) : Lp E 2 (μ.prod ν) :=
  (MathPhys.L2.simpleProductRep_memLp μ ν s hs).toLp (simpleProductRep ν s)

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.normedSpace

lemma productIsometry_rectangle (A : Set Y) (B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    MathPhys.L2.productIsometry μ ν (indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e)) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e := by
  apply Lp.ext
  filter_upwards [MathPhys.L2.productIsometry_indicator_ae μ ν A hA hAf (indicatorConstLp 2 hB hBf e),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
      (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hBf) (c := e)),
    indicatorConstLp_coeFn (μ := μ.prod ν) (p := 2) (hs := hA.prod hB)
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) (c := e)] with p h₁ h₂ h₃
  rw [h₁,h₃]
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [ha,hb,h₂]

def productUnitary : Lp (Lp E 2 ν) 2 μ ≃ₗᵢ[ℂ] Lp E 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective (MathPhys.L2.productIsometry μ ν) (MathPhys.L2.productIsometry_surjective μ ν)

lemma productUnitary_rectangle (A : Set Y) (B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    productUnitary μ ν (indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e)) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e :=
  productIsometry_rectangle μ ν A B hA hB hAf hBf e

def swapProduct : Lp E 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp E 2 (ν.prod μ) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ)))
    (fun v => ⟨Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := μ) (ν := ν)) v, by
      change Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := ν) (ν := μ))
        (Lp.compMeasurePreserving Prod.swap (Measure.measurePreserving_swap (μ := μ) (ν := ν)) v) = v
      rw [← Lp.compMeasurePreserving_comp_apply]
      have he : Prod.swap ∘ (Prod.swap : Z × Y → Y × Z) = id := by funext p; rfl
      simp only [he,Lp.compMeasurePreserving_id_apply]⟩)

omit [CompleteSpace E] in
lemma swapProduct_ae (v : Lp E 2 (μ.prod ν)) :
    swapProduct μ ν v =ᵐ[ν.prod μ] fun p => v p.swap :=
  Lp.coeFn_compMeasurePreserving _ _

omit [CompleteSpace E] [SigmaFinite μ] [SigmaFinite ν] in
lemma productFunction_memLp (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    MemLp (fun p : Y × Z => f p.1 • v p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).smul
      ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)).aestronglyMeasurable).mpr
  exact ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num) |>.mul_prod
    ((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num))).congr
    (Eventually.of_forall (fun p => by
      change ‖f p.1‖^2 * ‖v p.2‖^2 = ‖f p.1 • v p.2‖^2
      rw [norm_smul,mul_pow]))

def productFunction (f : Lp ℂ 2 μ) (v : Lp E 2 ν) : Lp E 2 (μ.prod ν) :=
  (productFunction_memLp μ ν f v).toLp _

omit [CompleteSpace E] [SigmaFinite μ] [SigmaFinite ν] in
lemma productFunction_ae (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    productFunction μ ν f v =ᵐ[μ.prod ν] fun p => f p.1 • v p.2 := MemLp.coeFn_toLp _

omit [CompleteSpace E] in
lemma productFunction_norm (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    ‖productFunction μ ν f v‖ = ‖f‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ p : Y × Z, ‖f p.1‖^2 * ‖v p.2‖^2 ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [productFunction_ae μ ν f v] with p hp
      rw [hp,norm_smul,mul_pow]
    _ = (∫ y, ‖f y‖^2 ∂μ) * (∫ z, ‖v z‖^2 ∂ν) := integral_prod_mul (μ := μ) (ν := ν) (fun y => ‖f y‖^2) (fun z => ‖v z‖^2)
    _ = (‖f‖ * ‖v‖)^2 := by rw [← MathPhys.L2.norm_sq (𝕜 := ℂ),← MathPhys.L2.norm_sq (𝕜 := ℂ)]; ring

omit [CompleteSpace E] [SigmaFinite μ] [SigmaFinite ν] in
lemma productFunction_add (f g : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    productFunction μ ν (f+g) v = productFunction μ ν f v + productFunction μ ν g v := by
  apply Lp.ext
  filter_upwards [productFunction_ae μ ν (f+g) v,productFunction_ae μ ν f v,productFunction_ae μ ν g v,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add f g),
    Lp.coeFn_add (productFunction μ ν f v) (productFunction μ ν g v)] with p h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₄ h₅
  rw [h₁,h₄,h₅,h₂,h₃,add_smul]

omit [CompleteSpace E] [SigmaFinite μ] [SigmaFinite ν] in
lemma productFunction_smul (c : ℂ) (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    productFunction μ ν (c • f) v = c • productFunction μ ν f v := by
  apply Lp.ext
  filter_upwards [productFunction_ae μ ν (c • f) v,productFunction_ae μ ν f v,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (productFunction μ ν f v)] with p h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply] at h₃ h₄
  rw [h₁,h₃,h₄,h₂,smul_smul,smul_eq_mul]

def productFunctionMap (v : Lp E 2 ν) : Lp ℂ 2 μ →L[ℂ] Lp E 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => productFunction μ ν f v
      map_add' := fun f g => productFunction_add μ ν f g v
      map_smul' := fun c f => productFunction_smul μ ν c f v }
    ‖v‖ (fun f => by
      change ‖productFunction μ ν f v‖ ≤ ‖v‖ * ‖f‖
      rw [productFunction_norm,mul_comm])

lemma productUnitary_tensor (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    productUnitary μ ν (tensorEmbedding μ f v) = productFunction μ ν f v := by
  let L := (productUnitary μ ν).toContinuousLinearEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℂ v |>.compLpL 2 μ)
  change L f = productFunctionMap μ ν v f
  apply Lp.induction (p := 2) (μ := μ) (by norm_num) (fun f => L f = productFunctionMap μ ν v f)
    ?_ ?_ (isClosed_eq L.continuous (productFunctionMap μ ν v).continuous) f
  · intro c A hA hAf
    change productUnitary μ ν ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp
      (indicatorConstLp 2 hA hAf.ne c)) = productFunction μ ν (indicatorConstLp 2 hA hAf.ne c) v
    rw [compLp_indicatorConst]
    apply Lp.ext
    filter_upwards [MathPhys.L2.productIsometry_indicator_ae μ ν A hA hAf.ne (c • v),
      productFunction_ae μ ν (indicatorConstLp 2 hA hAf.ne c) v,
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
        (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf.ne) (c := c)),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c v)] with p h₁ h₂ h₃ h₄
    change MathPhys.L2.productIsometry μ ν (indicatorConstLp 2 hA hAf.ne (c • v)) p = _
    rw [h₁,h₂,h₃]
    by_cases hp : p.1 ∈ A
    · simpa [hp] using h₄
    · simp [hp]
  · intro f g _ _ _ hf hg
    rw [map_add,map_add,hf,hg]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma product_slice_memLp (v : Lp E 2 (μ.prod ν)) :
    ∀ᵐ y ∂μ, MemLp (fun z => v (y,z)) 2 ν := by
  have hi := ((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)).prod_right_ae
  filter_upwards [hi] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable v).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hy

def spectatorContractionRep (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) (y : Y) : E :=
  ∫ z, (starRingEnd ℂ) (f z) • v (y,z) ∂ν

omit [CompleteSpace E] [SigmaFinite μ] in
lemma spectatorContractionRep_strong (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    StronglyMeasurable (spectatorContractionRep μ ν f v) :=
  (((Lp.stronglyMeasurable f).star.comp_measurable measurable_snd).smul
    (Lp.stronglyMeasurable v)).integral_prod_right'

omit [CompleteSpace E] in
lemma spectatorContractionRep_bound (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    ∀ᵐ y ∂μ, ‖spectatorContractionRep μ ν f v y‖^2 ≤
      ‖f‖^2 * (∫ z, ‖v (y,z)‖^2 ∂ν) := by
  filter_upwards [product_slice_memLp μ ν v] with y hy
  let w := hy.toLp (fun z => v (y,z))
  have he : spectatorContractionRep μ ν f v y = contraction ν f w := by
    symm
    exact contractionValue_congr_ae ν f w Filter.EventuallyEq.rfl hy.coeFn_toLp
  have hn : ‖w‖^2 = ∫ z, ‖v (y,z)‖^2 ∂ν := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    exact integral_congr_ae (hy.coeFn_toLp.mono (fun z hz => congrArg (fun e : E => ‖e‖^2) hz))
  have hb := (contraction ν f).le_opNorm w
  have hb' : ‖contraction ν f w‖ ≤ ‖f‖ * ‖w‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (contraction_norm ν f) (norm_nonneg _))
  rw [he]
  nlinarith [norm_nonneg (contraction ν f w),norm_nonneg f,norm_nonneg w]

omit [CompleteSpace E] in
lemma spectatorContractionRep_memLp (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    MemLp (spectatorContractionRep μ ν f v) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (spectatorContractionRep_strong μ ν f v).aestronglyMeasurable).mpr
  apply (((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)).integral_prod_left.const_mul (‖f‖^2)).mono'
    ((spectatorContractionRep_strong μ ν f v).norm.pow 2).aestronglyMeasurable
  filter_upwards [spectatorContractionRep_bound μ ν f v] with y hy
  change ‖(‖spectatorContractionRep μ ν f v y‖^2 : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact hy

def spectatorContractionClass (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) : Lp E 2 μ :=
  (spectatorContractionRep_memLp μ ν f v).toLp _

omit [CompleteSpace E] in
lemma spectatorContractionClass_ae (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    spectatorContractionClass μ ν f v =ᵐ[μ] spectatorContractionRep μ ν f v := MemLp.coeFn_toLp _

omit [CompleteSpace E] [SigmaFinite ν] in
lemma slice_contraction_integrable (f : Lp ℂ 2 ν) {v : Z → E} (hv : MemLp v 2 ν) :
    Integrable (fun z => (starRingEnd ℂ) (f z) • v z) ν := by
  apply (contraction_integrable ν f (hv.toLp v)).congr
  exact hv.coeFn_toLp.mono (fun z hz => congrArg (fun e : E => (starRingEnd ℂ) (f z) • e) hz)

omit [CompleteSpace E] in
lemma spectatorContractionClass_norm (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    ‖spectatorContractionClass μ ν f v‖ ≤ ‖f‖ * ‖v‖ := by
  have hn : ‖spectatorContractionClass μ ν f v‖^2 ≤ ‖f‖^2 * ‖v‖^2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    calc
      _ = ∫ y, ‖spectatorContractionRep μ ν f v y‖^2 ∂μ := by
        exact integral_congr_ae ((spectatorContractionClass_ae μ ν f v).mono
          (fun y hy => congrArg (fun e : E => ‖e‖^2) hy))
      _ ≤ ∫ y, ‖f‖^2 * (∫ z, ‖v (y,z)‖^2 ∂ν) ∂μ :=
        integral_mono_ae ((spectatorContractionRep_memLp μ ν f v).integrable_norm_pow (p := 2) (by norm_num))
          (((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)).integral_prod_left.const_mul _)
          (spectatorContractionRep_bound μ ν f v)
      _ = ‖f‖^2 * ‖v‖^2 := by
        rw [integral_const_mul,← integral_prod _ ((Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)),
          ← MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (norm_nonneg v))).mp
  simpa only [mul_pow] using hn

omit [CompleteSpace E] in
lemma spectatorContractionClass_add (f : Lp ℂ 2 ν) (v w : Lp E 2 (μ.prod ν)) :
    spectatorContractionClass μ ν f (v+w) = spectatorContractionClass μ ν f v + spectatorContractionClass μ ν f w := by
  apply Lp.ext
  filter_upwards [spectatorContractionClass_ae μ ν f (v+w),spectatorContractionClass_ae μ ν f v,
    spectatorContractionClass_ae μ ν f w,product_slice_memLp μ ν v,product_slice_memLp μ ν w,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_add v w),
    Lp.coeFn_add (spectatorContractionClass μ ν f v) (spectatorContractionClass μ ν f w)] with y h₁ h₂ h₃ hv hw ha h₄
  simp only [Pi.add_apply] at h₄
  rw [h₁,h₄,h₂,h₃]
  change (∫ z, (starRingEnd ℂ) (f z) • (v+w) (y,z) ∂ν) = _
  calc
    _ = ∫ z, ((starRingEnd ℂ) (f z) • v (y,z) + (starRingEnd ℂ) (f z) • w (y,z)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with z hz
      simp only [Pi.add_apply] at hz
      rw [hz,smul_add]
    _ = _ := integral_add (slice_contraction_integrable ν f hv) (slice_contraction_integrable ν f hw)

omit [CompleteSpace E] in
lemma spectatorContractionClass_smul (c : ℂ) (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    spectatorContractionClass μ ν f (c • v) = c • spectatorContractionClass μ ν f v := by
  apply Lp.ext
  filter_upwards [spectatorContractionClass_ae μ ν f (c • v),spectatorContractionClass_ae μ ν f v,
    Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c v),
    Lp.coeFn_smul c (spectatorContractionClass μ ν f v)] with y h₁ h₂ ha h₃
  simp only [Pi.smul_apply] at h₃
  rw [h₁,h₃,h₂]
  change (∫ z, (starRingEnd ℂ) (f z) • (c • v) (y,z) ∂ν) = _
  calc
    _ = ∫ z, c • ((starRingEnd ℂ) (f z) • v (y,z)) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with z hz
      simp only [Pi.smul_apply] at hz
      rw [hz,smul_comm]
    _ = _ := integral_smul c _

def spectatorContraction (f : Lp ℂ 2 ν) : Lp E 2 (μ.prod ν) →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun v => spectatorContractionClass μ ν f v
      map_add' := fun v w => spectatorContractionClass_add μ ν f v w
      map_smul' := fun c v => spectatorContractionClass_smul μ ν c f v }
    ‖f‖ (fun v => spectatorContractionClass_norm μ ν f v)

omit [CompleteSpace E] in
lemma spectatorContraction_productFunction (f : Lp ℂ 2 ν) (γ : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    spectatorContraction μ ν f (productFunction μ ν γ v) = tensorEmbedding μ γ (contraction ν f v) := by
  apply Lp.ext
  filter_upwards [spectatorContractionClass_ae μ ν f (productFunction μ ν γ v),
    Measure.ae_ae_of_ae_prod (productFunction_ae μ ν γ v),
    tensorEmbedding_ae μ γ (contraction ν f v)] with y h₁ ha h₂
  change spectatorContractionClass μ ν f (productFunction μ ν γ v) y = _
  rw [h₁,h₂]
  change (∫ z, (starRingEnd ℂ) (f z) • productFunction μ ν γ v (y,z) ∂ν) =
    γ y • (∫ z, (starRingEnd ℂ) (f z) • v z ∂ν)
  calc
    _ = ∫ z, γ y • ((starRingEnd ℂ) (f z) • v z) ∂ν := by
      apply integral_congr_ae
      filter_upwards [ha] with z hz
      rw [hz,smul_comm]
    _ = _ := integral_smul _ _

lemma productFunction_indicator (A : Set Y) (B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    productFunction μ ν (indicatorConstLp 2 hA hAf (1 : ℂ)) (indicatorConstLp 2 hB hBf e) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e := by
  rw [← productUnitary_tensor,tensorEmbedding_apply,simpleTensor_indicatorConst,productUnitary_rectangle]

lemma spectatorContraction_identification (f : Lp ℂ 2 ν) (v : Lp E 2 (μ.prod ν)) :
    spectatorContraction μ ν f v = amplify μ (contraction (E := E) ν f) ((productUnitary (E := E) μ ν).symm v) := by
  have h : spectatorContraction (E := E) μ ν f = (amplify μ (contraction (E := E) ν f)).comp
      (productUnitary (E := E) μ ν).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply MathPhys.L2.product_map_ext μ ν
    intro A B hA hB hAf hBf e
    have hi : (productUnitary (E := E) μ ν).symm
        (indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e) =
        indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e) := by
      exact (congrArg (productUnitary (E := E) μ ν).symm
        (productUnitary_rectangle μ ν A B hA hB hAf hBf e)).symm.trans
        ((productUnitary (E := E) μ ν).symm_apply_apply _)
    change spectatorContraction μ ν f _ = amplify μ (contraction (E := E) ν f) ((productUnitary (E := E) μ ν).symm _)
    rw [hi,← productFunction_indicator μ ν A B hA hB hAf hBf e,
      spectatorContraction_productFunction,tensorEmbedding_apply,simpleTensor_indicatorConst,amplify_indicator]
  exact congrArg (fun T => T v) h

def spectatorPullback (ρ : Z → Z) (hρ : MeasurePreserving ρ ν ν) :
    Lp E 2 (μ.prod ν) →L[ℂ] Lp E 2 (μ.prod ν) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (Prod.map id ρ) ((MeasurePreserving.id μ).prod hρ)).toContinuousLinearMap

omit [CompleteSpace E] in
lemma spectatorPullback_ae (ρ : Z → Z) (hρ : MeasurePreserving ρ ν ν) (v : Lp E 2 (μ.prod ν)) :
    spectatorPullback μ ν ρ hρ v =ᵐ[μ.prod ν] fun p => v (p.1,ρ p.2) :=
  Lp.coeFn_compMeasurePreserving _ _

lemma productUnitary_spectator (ρ : Z → Z) (hρ : MeasurePreserving ρ ν ν)
    (u : Lp (Lp E 2 ν) 2 μ) :
    productUnitary μ ν (amplify μ (Lp.compMeasurePreservingₗᵢ ℂ ρ hρ).toContinuousLinearMap u) =
      spectatorPullback μ ν ρ hρ (productUnitary μ ν u) := by
  let R : Lp E 2 ν →L[ℂ] Lp E 2 ν := (Lp.compMeasurePreservingₗᵢ ℂ ρ hρ).toContinuousLinearMap
  have h : (productUnitary μ ν).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((amplify μ R).comp (productUnitary μ ν).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      spectatorPullback μ ν ρ hρ := by
    apply MathPhys.L2.product_map_ext μ ν
    intro A B hA hB hAf hBf e
    have hB' : MeasurableSet (ρ ⁻¹' B) := hB.preimage hρ.measurable
    have hBf' : ν (ρ ⁻¹' B) ≠ ∞ := by rwa [hρ.measure_preimage hB.nullMeasurableSet]
    let hf : (μ.prod ν) (A ×ˢ B) ≠ ∞ := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf
    have hi : (productUnitary μ ν).symm (indicatorConstLp 2 (hA.prod hB) hf e) =
        indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e) := by
      exact (congrArg (productUnitary (E := E) μ ν).symm
        (productUnitary_rectangle μ ν A B hA hB hAf hBf e)).symm.trans
        ((productUnitary (E := E) μ ν).symm_apply_apply _)
    have hR : R (indicatorConstLp 2 hB hBf e) = indicatorConstLp 2 hB' hBf' e :=
      Lp.indicatorConstLp_compMeasurePreserving hB hBf e hρ
    have hS : spectatorPullback μ ν ρ hρ (indicatorConstLp 2 (hA.prod hB) hf e) =
        indicatorConstLp 2 (hA.prod hB') (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf') e := by
      change Lp.compMeasurePreserving (Prod.map id ρ) ((MeasurePreserving.id μ).prod hρ) _ = _
      rw [Lp.indicatorConstLp_compMeasurePreserving]
      apply MathPhys.L2.indicatorLp_set_congr
      ext p; rfl
    change productUnitary μ ν (amplify μ R ((productUnitary μ ν).symm _)) = _
    rw [hi,amplify_indicator,hR,productUnitary_rectangle,hS]
  have he := congrArg (fun L => L (productUnitary μ ν u)) h
  change productUnitary μ ν (amplify μ R ((productUnitary μ ν).symm (productUnitary μ ν u))) = _ at he
  simpa only [LinearIsometryEquiv.symm_apply_apply] using he

end ProductSimple

end WeakCoupling.Analysis.L2
