module

public import WeakCoupling.WeightedEquation.Hilbert.Vector
public import WeakCoupling.WeightedEquation.Operator.EtaIntegral

/-!
# Kernel Action

The weighted kernel integral equals the Hilbert-space integral-operator action after
multiplication by the physical weight.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Hilbert

private theorem kernel_scalar (a b F g v mu : ℝ) (hb : b^2 = mu) :
    (a : ℂ)*(F : ℂ)*(b : ℂ)*((g : ℂ)*(b : ℂ)*(v : ℂ)) =
      (g : ℂ)*(a : ℂ)*((F*mu*v : ℝ) : ℂ) := by
  rw [←hb,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (eta : Fock.Momentum → ℝ) (hEta : AEStronglyMeasurable eta volume) (M : ℝ)
    (hM : 0 ≤ M) (hBound : ∀ᵐ r ∂volume, |eta r| ≤ M*Analysis.Measure.omega r)

/-- The single-row substitution uses the exact identity w squared equals mu. -/
theorem coefficient_kernel_row (q r : Fock.Momentum) :
    Threshold.Operator.kernel e he g hg hs P q r*coefficient g P eta r =
      (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*
        ((Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r : ℝ) : ℂ) :=
  kernel_scalar (Analysis.Measure.wDensity P q) (Analysis.Measure.wDensity P r)
    (Kernel.Regularity.remainderKernel e he g hg hs P q r) g (eta r) (Analysis.Measure.muDensity P r) (Analysis.Measure.wDensity_sq P r)

include hM in
/-- Both rows are absolutely integrable; the identity uses one integral only. -/
theorem vector_kernel_row (q : Fock.Momentum) :
    Integrable (fun r => Threshold.Operator.kernel e he g hg hs P q r*
      vector g P hP eta hEta M hBound r) volume ∧
    Integrable (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r) volume ∧
    (∫ r, Threshold.Operator.kernel e he g hg hs P q r*
      vector g P hP eta hEta M hBound r) =
        (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(WeightedEquation.Operator.etaIntegral e he g hg hs P eta q : ℂ) := by
  let x := vector g P hP eta hEta M hBound
  have hk := Analysis.IntegralOperator.kernelRow_integrable (Threshold.Operator.kernelMajorant P) (Threshold.Operator.kernelMajorant_memLp P hP)
    (Threshold.Operator.kernel e he g hg hs P) (Threshold.Operator.kernel_measurable e he g hg hs P)
    Threshold.Operator.kernelBound (Threshold.Operator.kernelBound_bound e he g hg hs P hP) x q
  obtain ⟨CI,hCI,hI⟩ := WeightedEquation.Operator.etaIntegral_uniform
  have hi := (hI e he g hg hs P hP M hM eta hEta hBound q).1
  refine ⟨hk,hi,?_⟩
  calc
    _ = ∫ r, (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*
        ((Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [vector_ae g P hP eta hEta M hBound] with r hr
      rw [hr]
      exact coefficient_kernel_row e he g hg hs P eta q r
    _ = (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(WeightedEquation.Operator.etaIntegral e he g hg hs P eta q : ℂ) := by
      rw [integral_const_mul,integral_complex_ofReal]
      rfl

include hM in
theorem vector_integralOperator_ae :
    Threshold.Operator.integralOperator e he g hg hs P hP (vector g P hP eta hEta M hBound)
      =ᵐ[volume] (fun q => (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*
        (WeightedEquation.Operator.etaIntegral e he g hg hs P eta q : ℂ)) := by
  filter_upwards [Threshold.Operator.integralOperator_ae e he g hg hs P hP
    (vector g P hP eta hEta M hBound)] with q hq
  exact hq.trans (vector_kernel_row e he g hg hs P hP eta hEta M hM hBound q).2.2

end WeakCoupling.WeightedEquation.Hilbert
