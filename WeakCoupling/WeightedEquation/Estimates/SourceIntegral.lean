module

public import WeakCoupling.WeightedEquation.Hilbert.Vector
public import WeakCoupling.WeightedEquation.Operator.Kernel
public import WeakCoupling.WeightedEquation.Operator.Source

/-!
# Source Integral

The weighted solution has an absolutely convergent pairing with the threshold source.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

private theorem source_inner_scalar (g w psi eta mu : ℝ) (hmu : w^2 = mu) :
    ⟪(g : ℂ)*(w : ℂ)*(psi : ℂ),(g : ℂ)*(w : ℂ)*(eta : ℂ)⟫_ℂ =
      ((g^2*(psi*eta*mu) : ℝ) : ℂ) := by
  rw [←hmu]
  simp only [RCLike.inner_apply',map_mul,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q)

include hP hEta hBound in
theorem source_product_integrable :
    Integrable (fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs P q*eta q*Analysis.Measure.muDensity P q) volume := by
  obtain ⟨C,hC,hPsi⟩ := Kernel.Cancellation.psi_uniform_bound
  have hm : AEStronglyMeasurable
      (fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs P q*eta q*Analysis.Measure.muDensity P q) volume :=
    ((Threshold.Operator.kernelPsi_measurable e he g hg hs P).aestronglyMeasurable.mul hEta).mul
      (Analysis.Measure.muDensity_measurable P).aestronglyMeasurable
  apply ((WeightedEquation.Operator.kernelDensity_integrable P hP).const_mul ((2*C)*M)).mono' hm
  filter_upwards [hBound] with q hq
  have hpsi : |Kernel.Regularity.psi e he g hg hs P q| ≤ (2*C)*Analysis.Measure.omega q := by
    have hsum : Analysis.Measure.omega q+‖P‖ ≤ 2 := by linarith [Analysis.Measure.omega_le_one q]
    have h := (hPsi e he g hg hs P q hP).trans
      (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC.le (Analysis.Measure.omega_nonneg q)))
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have h := mul_le_mul hpsi hq (abs_nonneg (eta q)) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC.le) (Analysis.Measure.omega_nonneg q))
  have h' := mul_le_mul_of_nonneg_right h (Analysis.Measure.muDensity_nonneg P q)
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Analysis.Measure.muDensity_nonneg P q),
    WeightedEquation.Operator.kernelDensity,pow_two,mul_assoc,mul_comm,mul_left_comm] using h'

/-- Absolutely convergent N integral, before inverse identification. -/
theorem source_inner_vector_integral :
    ⟪Threshold.Operator.sourceVector e he g hg hs P hP,
      WeightedEquation.Hilbert.vector g P hP eta hEta M hBound⟫_ℂ =
      ((g^2*(∫ q : Fock.Momentum,Kernel.Regularity.psi e he g hg hs P q*eta q*Analysis.Measure.muDensity P q) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ q : Fock.Momentum,((g^2*(Kernel.Regularity.psi e he g hg hs P q*eta q*Analysis.Measure.muDensity P q) : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [Threshold.Operator.sourceVector_ae e he g hg hs P hP,
        WeightedEquation.Hilbert.vector_ae g P hP eta hEta M hBound] with q hb hx
      rw [hb,hx]
      exact source_inner_scalar g (Analysis.Measure.wDensity P q) (Kernel.Regularity.psi e he g hg hs P q)
        (eta q) (Analysis.Measure.muDensity P q) (Analysis.Measure.wDensity_sq P q)
    _ = _ := by rw [integral_complex_ofReal,integral_const_mul]

end WeakCoupling.WeightedEquation.Estimates
