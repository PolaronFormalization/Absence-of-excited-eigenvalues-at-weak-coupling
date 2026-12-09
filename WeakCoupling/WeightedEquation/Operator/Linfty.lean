module

public import WeakCoupling.WeightedEquation.Operator.IntegralRows

/-!
# Operator

A bounded real-linear map on the existing ordinary L∞ quotient.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

theorem linftyReal_norm_le_of_ae_bound (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ᵐ q ∂volume, ‖f q‖ ≤ B) : ‖f‖ ≤ B := by
  have h : eLpNorm f ⊤ volume ≤ ENNReal.ofReal B := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
    exact eLpNormEssSup_le_of_ae_bound hb
  simpa only [Lp.norm_def,ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ q r, ‖normalizedKernel e he g hg hs P q r‖ ≤ C*kernelDensity P r)

include hP hC hK in
theorem normalizedIntegral_memLp (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    MemLp (normalizedIntegral e he g hg hs P f) ⊤ volume := by
  apply memLp_top_of_bound (normalizedIntegral_aestronglyMeasurable e he g hg hs P f)
    ((C*(∫ r,kernelDensity P r))*‖f‖)
  exact Eventually.of_forall (normalizedIntegral_norm_le e he g hg hs P hP C hC hK f)

def linftyValue (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (normalizedIntegral_memLp e he g hg hs P hP C hC hK f).toLp
    (normalizedIntegral e he g hg hs P f)

theorem linftyValue_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    linftyValue e he g hg hs P hP C hC hK f =ᵐ[volume]
      normalizedIntegral e he g hg hs P f := MemLp.coeFn_toLp _

include hP hC hK in
theorem normalizedIntegral_add (f z : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) :
    normalizedIntegral e he g hg hs P (f+z) q =
      normalizedIntegral e he g hg hs P f q+normalizedIntegral e he g hg hs P z q := by
  unfold normalizedIntegral
  calc
    _ = ∫ r, (normalizedKernel e he g hg hs P q r*f r+
        normalizedKernel e he g hg hs P q r*z r) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f z] with r hr
      rw [hr,Pi.add_apply,mul_add]
    _ = _ := integral_add
      (normalizedIntegral_integrable e he g hg hs P hP C hC hK f q)
      (normalizedIntegral_integrable e he g hg hs P hP C hC hK z q)

theorem normalizedIntegral_smul (a : ℝ) (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) :
    normalizedIntegral e he g hg hs P (a • f) q =
      a*normalizedIntegral e he g hg hs P f q := by
  unfold normalizedIntegral
  calc
    _ = ∫ r, a*(normalizedKernel e he g hg hs P q r*f r) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul a f] with r hr
      rw [hr,Pi.smul_apply,smul_eq_mul]
      ring
    _ = _ := integral_const_mul _ _

def linftyLinearMap :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →ₗ[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) where
  toFun := linftyValue e he g hg hs P hP C hC hK
  map_add' f z := by
    apply Lp.ext
    filter_upwards [linftyValue_ae e he g hg hs P hP C hC hK (f+z),
      linftyValue_ae e he g hg hs P hP C hC hK f,
      linftyValue_ae e he g hg hs P hP C hC hK z,
      Lp.coeFn_add (linftyValue e he g hg hs P hP C hC hK f)
        (linftyValue e he g hg hs P hP C hC hK z)] with q hsum hf hz hout
    rw [hsum,hout,Pi.add_apply,hf,hz]
    exact normalizedIntegral_add e he g hg hs P hP C hC hK f z q
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [linftyValue_ae e he g hg hs P hP C hC hK (a • f),
      linftyValue_ae e he g hg hs P hP C hC hK f,
      Lp.coeFn_smul a (linftyValue e he g hg hs P hP C hC hK f)] with q hin hf hout
    simp only [RingHom.id_apply]
    rw [hin,hout,Pi.smul_apply,hf,smul_eq_mul]
    exact normalizedIntegral_smul e he g hg hs P a f q

private theorem linftyValue_bound (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    ‖linftyValue e he g hg hs P hP C hC hK f‖ ≤
      (C*(∫ r,kernelDensity P r))*‖f‖ := by
  apply linftyReal_norm_le_of_ae_bound _ _
    (mul_nonneg (mul_nonneg hC (integral_nonneg (kernelDensity_nonnegative P))) (norm_nonneg f))
  filter_upwards [linftyValue_ae e he g hg hs P hP C hC hK f] with q hq
  rw [hq]
  exact normalizedIntegral_norm_le e he g hg hs P hP C hC hK f q

/-- A bounded real-linear map on the existing ordinary L-infinity quotient. -/
def linftyOperatorWithBound :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (linftyLinearMap e he g hg hs P hP C hC hK).mkContinuous
    (C*(∫ r,kernelDensity P r))
    (by exact linftyValue_bound e he g hg hs P hP C hC hK)

theorem linftyOperatorWithBound_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    linftyOperatorWithBound e he g hg hs P hP C hC hK f =ᵐ[volume]
      normalizedIntegral e he g hg hs P f := linftyValue_ae e he g hg hs P hP C hC hK f

theorem linftyOperatorWithBound_norm_le :
    ‖linftyOperatorWithBound e he g hg hs P hP C hC hK‖ ≤ C*(∫ r,kernelDensity P r) :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hC (integral_nonneg (kernelDensity_nonnegative P))) _

theorem normalizedIntegral_zero (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    normalizedIntegral e he g hg hs P f 0 = 0 := by
  simp [normalizedIntegral,normalizedKernel]

end WeakCoupling.WeightedEquation.Operator
