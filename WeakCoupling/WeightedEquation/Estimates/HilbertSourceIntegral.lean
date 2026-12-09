module

public import WeakCoupling.WeightedEquation.Estimates.Basic

/-!
# Hilbert Source Integral

The raw U integrand is absolutely integrable at nonzero momentum, also when g=0.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

private theorem hilbert_inner_scalar (g w eta mu : ℝ) (hmu : w^2 = mu) :
    ⟪(g : ℂ)*(w : ℂ)*(eta : ℂ),(g : ℂ)*(w : ℂ)⟫_ℂ =
      ((g^2*(eta*mu) : ℝ) : ℂ) := by
  rw [←hmu]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

variable (g : ℝ) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (hP0 : P ≠ 0)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q)

include hEta hP0 hM hBound in
/-- The raw U integrand is absolutely integrable at nonzero momentum, also when g=0. -/
theorem eta_mu_integrable : Integrable (fun q : Fock.Momentum => eta q*Analysis.Measure.muDensity P q) volume := by
  have hm : AEStronglyMeasurable (fun q : Fock.Momentum => eta q*Analysis.Measure.muDensity P q) volume :=
    hEta.mul (Analysis.Measure.muDensity_measurable P).aestronglyMeasurable
  apply ((Analysis.Measure.muDensity_integrable_bound P hP0).1.const_mul M).mono' hm
  filter_upwards [hBound] with q hq
  have he : |eta q| ≤ M := hq.trans (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left (Analysis.Measure.omega_le_one q) hM))
  have h := mul_le_mul_of_nonneg_right he (Analysis.Measure.muDensity_nonneg P q)
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Analysis.Measure.muDensity_nonneg P q)] using h

/-- The complex Hilbert pairing is the real absolutely convergent U integral. -/
theorem vector_inner_translatedSource_integral :
    ⟪WeightedEquation.Hilbert.vector g P hP eta hEta M hBound,Threshold.Form.translatedHilbertSource g P hP0⟫_ℂ =
      ((g^2*(∫ q : Fock.Momentum,eta q*Analysis.Measure.muDensity P q) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ q : Fock.Momentum,((g^2*(eta q*Analysis.Measure.muDensity P q) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [WeightedEquation.Hilbert.vector_ae g P hP eta hEta M hBound,
        Threshold.Form.translatedHilbertSource_ae g P hP0] with q hx ht
      rw [hx,ht]
      exact hilbert_inner_scalar g (Analysis.Measure.wDensity P q) (eta q) (Analysis.Measure.muDensity P q) (Analysis.Measure.wDensity_sq P q)
    _ = _ := by rw [integral_complex_ofReal,integral_const_mul]

end WeakCoupling.WeightedEquation.Estimates
