module

public import WeakCoupling.WeightedEquation.Operator.Source

/-!
# Eta Integral

The weighted correction integral is absolutely convergent and satisfies a uniform bound.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

def etaIntegral (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P : Fock.Momentum) (eta : Fock.Momentum → ℝ) (q : Fock.Momentum) : ℝ :=
  ∫ r, Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum)

theorem etaIntegral_zero (eta : Fock.Momentum → ℝ) :
    etaIntegral e he g hg hs P eta 0 = 0 := by
  simp only [etaIntegral,Kernel.Cancellation.remainderKernel_left_zero,zero_mul,integral_zero]

theorem etaIntegral_congr_ae (eta zeta : Fock.Momentum → ℝ)
    (hz : eta =ᵐ[volume] zeta) (q : Fock.Momentum) :
    etaIntegral e he g hg hs P eta q = etaIntegral e he g hg hs P zeta q := by
  apply integral_congr_ae
  filter_upwards [hz] with r hr
  rw [hr]

/-- No unweighted mu integrability is used: exactly omega squared times mu
controls every input bounded by M omega. -/
theorem etaIntegral_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ∀ (M : ℝ), 0 ≤ M → ∀ (eta : Fock.Momentum → ℝ), AEStronglyMeasurable eta volume →
      (∀ᵐ r ∂volume, |eta r| ≤ M*Analysis.Measure.omega r) → ∀ q : Fock.Momentum,
      Integrable (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r) volume ∧
      ‖etaIntegral e he g hg hs P eta q‖ ≤ CW*M*Analysis.Measure.omega q := by
  obtain ⟨C,hC,hF⟩ := Kernel.Cancellation.remainderKernel_uniform_bound
  obtain ⟨CI,hCI,hI⟩ := kernelDensity_integral_uniform
  refine Exists.intro (C*CI) ?_
  refine And.intro (mul_pos hC hCI) ?_
  intro e he g hg hs P hP M hM eta hEta hBound q
  have hqr : Measurable (fun r : Fock.Momentum => (q,r)) :=
    measurable_const.prodMk measurable_id
  have hcomp : Measurable ((Function.uncurry (Kernel.Regularity.remainderKernel e he g hg hs P)) ∘
      (fun r : Fock.Momentum => (q,r))) :=
    (Threshold.Operator.remainderKernel_measurable e he g hg hs P).comp hqr
  have hmF : Measurable (fun r : Fock.Momentum => Kernel.Regularity.remainderKernel e he g hg hs P q r) := by
    simpa only [Function.comp_def,Function.uncurry] using! hcomp
  have hmeas : AEStronglyMeasurable
      (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r) volume := by
    simpa only [Pi.mul_def] using!
      (hmF.mul (Analysis.Measure.muDensity_measurable P)).aestronglyMeasurable.mul hEta
  have hnon : 0 ≤ C*M*Analysis.Measure.omega q := mul_nonneg (mul_nonneg hC.le hM) (Analysis.Measure.omega_nonneg q)
  have hdom : ∀ᵐ r ∂volume,
      ‖Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r‖ ≤
        (C*M*Analysis.Measure.omega q)*kernelDensity P r := by
    filter_upwards [hBound] with r hr
    simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Analysis.Measure.muDensity_nonneg P r)]
    have h := mul_le_mul
      (mul_le_mul_of_nonneg_right (hF e he g hg hs P q r hP) (Analysis.Measure.muDensity_nonneg P r)) hr
      (abs_nonneg (eta r))
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le (Analysis.Measure.omega_nonneg q)) (Analysis.Measure.omega_nonneg r)) (Analysis.Measure.muDensity_nonneg P r))
    simpa only [kernelDensity,pow_two,mul_assoc,mul_comm,mul_left_comm] using h
  have hi := (kernelDensity_integrable P hP).const_mul (C*M*Analysis.Measure.omega q)
  have hIntegrable : Integrable
      (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r) volume :=
    hi.mono' hmeas hdom
  refine And.intro hIntegrable ?_
  have hN := norm_integral_le_of_norm_le hi hdom
  have hN' : ‖etaIntegral e he g hg hs P eta q‖ ≤
      (C*M*Analysis.Measure.omega q)*(∫ r,kernelDensity P r) := by
    simpa only [etaIntegral,integral_const_mul] using hN
  exact hN'.trans (by
    have h := mul_le_mul_of_nonneg_left (hI P hP) hnon
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h)

/-- The weighted input formula is an identity of raw integral representatives,
including q=0; the input is still the existing ordinary L-infinity class. -/
theorem etaIntegral_omega_mul (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) :
    etaIntegral e he g hg hs P (fun r => Analysis.Measure.omega r*f r) q =
      Analysis.Measure.omega q*normalizedIntegral e he g hg hs P f q := by
  by_cases hq : q = 0
  · subst q
    rw [etaIntegral_zero]
    simp [Analysis.Measure.omega]
  · have ho : Analysis.Measure.omega q ≠ 0 := ne_of_gt (lt_min (norm_pos_iff.mpr hq) zero_lt_one)
    unfold etaIntegral normalizedIntegral
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by
      simp only [normalizedKernel,ite_eq_right hq,div_eq_mul_inv]
      field_simp [ho])

end WeakCoupling.WeightedEquation.Operator
