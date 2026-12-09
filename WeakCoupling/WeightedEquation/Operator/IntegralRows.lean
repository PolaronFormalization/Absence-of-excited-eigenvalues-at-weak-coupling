module

public import WeakCoupling.WeightedEquation.Operator.Kernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Rows

L∞ representatives satisfy their essential norm bound.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

/-- L-infinity representatives satisfy their essential norm bound. -/
theorem linftyReal_ae_norm_le (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    ∀ᵐ r ∂volume, ‖f r‖ ≤ ‖f‖ :=
  ae_le_lpNorm_exponent_top (Lp.memLp f)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ q r, ‖normalizedKernel e he g hg hs P q r‖ ≤ C*kernelDensity P r)

/-- The integral on ordinary real L-infinity representatives. -/
def normalizedIntegral (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) : ℝ :=
  ∫ r, normalizedKernel e he g hg hs P q r*f r

include hC hK in
theorem normalizedIntegral_integrand_bound (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (q : Fock.Momentum) :
    ∀ᵐ r ∂volume, ‖normalizedKernel e he g hg hs P q r*f r‖ ≤
      (C*‖f‖)*kernelDensity P r := by
  filter_upwards [linftyReal_ae_norm_le f] with r hr
  rw [norm_mul]
  have h := mul_le_mul (hK q r) hr (norm_nonneg _) (mul_nonneg hC (kernelDensity_nonnegative P r))
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

include hP hC hK in
theorem normalizedIntegral_integrable (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (q : Fock.Momentum) :
    Integrable (fun r => normalizedKernel e he g hg hs P q r*f r) volume := by
  have hm : Measurable (fun r => normalizedKernel e he g hg hs P q r) :=
    (normalizedKernel_measurable e he g hg hs P).comp
      (measurable_const.prodMk measurable_id)
  exact ((kernelDensity_integrable P hP).const_mul (C*‖f‖)).mono'
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (normalizedIntegral_integrand_bound e he g hg hs P C hC hK f q)

theorem normalizedIntegral_aestronglyMeasurable
    (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    AEStronglyMeasurable (normalizedIntegral e he g hg hs P f) volume := by
  have hm : AEStronglyMeasurable
      (fun qr : Fock.Momentum × Fock.Momentum => normalizedKernel e he g hg hs P qr.1 qr.2*f qr.2)
      (volume.prod volume) :=
    (normalizedKernel_measurable e he g hg hs P).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).comp_snd
  exact hm.integral_prod_right'

include hP hC hK in
theorem normalizedIntegral_norm_le (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (q : Fock.Momentum) :
    ‖normalizedIntegral e he g hg hs P f q‖ ≤
      (C*(∫ r, kernelDensity P r))*‖f‖ := by
  have h := norm_integral_le_of_norm_le
    ((kernelDensity_integrable P hP).const_mul (C*‖f‖))
    (normalizedIntegral_integrand_bound e he g hg hs P C hC hK f q)
  simpa only [normalizedIntegral,integral_const_mul,integral_mul_const,mul_assoc,mul_comm,mul_left_comm] using h

/-- Integrating against this density respects any AE change of input representative. -/
theorem normalizedIntegral_congr_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (z : Fock.Momentum → ℝ) (hz : z =ᵐ[volume] f) (q : Fock.Momentum) :
    (∫ r, normalizedKernel e he g hg hs P q r*z r) =
      normalizedIntegral e he g hg hs P f q := by
  apply integral_congr_ae
  filter_upwards [hz] with r hr
  rw [hr]

end WeakCoupling.WeightedEquation.Operator
