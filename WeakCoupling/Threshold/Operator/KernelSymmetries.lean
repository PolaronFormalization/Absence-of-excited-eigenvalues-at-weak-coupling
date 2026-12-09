module

public import WeakCoupling.Threshold.Operator.Integral

/-!
# Kernel Symmetries

The bounded integral operator is self-adjoint and commutes with conjugation; the source
vector is real.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

theorem kernel_hermitian (q r : Fock.Momentum) :
    kernel e he g hg hs P q r =
      (starRingEnd ℂ) (kernel e he g hg hs P r q) := by
  simp only [kernel,map_mul,Complex.conj_ofReal]
  rw [Kernel.Cancellation.remainderKernel_symmetric e he g hg hs P r q]
  ring

theorem kernel_real (q r : Fock.Momentum) :
    (starRingEnd ℂ) (kernel e he g hg hs P q r) =
      kernel e he g hg hs P q r := by
  simp only [kernel,map_mul,Complex.conj_ofReal]

theorem sourceCoefficient_real (q : Fock.Momentum) :
    (starRingEnd ℂ) (sourceCoefficient e he g hg hs P q) =
      sourceCoefficient e he g hg hs P q := by
  simp only [sourceCoefficient,map_mul,Complex.conj_ofReal]

theorem integralOperator_isSelfAdjoint :
    (integralOperator e he g hg hs P hP).adjoint = integralOperator e he g hg hs P hP := by
  exact Analysis.IntegralOperator.kernelIntegralOperator_adjoint (kernelMajorant P) (kernelMajorant_memLp P hP)
    (kernelMajorant_nonnegative P) (kernel e he g hg hs P)
    (kernel_measurable e he g hg hs P) kernelBound
    kernelBound_positive.le (kernelBound_bound e he g hg hs P hP)
    (Eventually.of_forall (fun z => kernel_hermitian e he g hg hs P z.1 z.2))

theorem integralOperator_conjugation (f : Fock.OneParticleSpace) :
    integralOperator e he g hg hs P hP (_root_.Fock.oneParticleConjugation f) =
      _root_.Fock.oneParticleConjugation (integralOperator e he g hg hs P hP f) := by
  exact Analysis.IntegralOperator.kernelIntegralOperator_conjugation (kernelMajorant P) (kernelMajorant_memLp P hP)
    (kernelMajorant_nonnegative P) (kernel e he g hg hs P)
    (kernel_measurable e he g hg hs P) kernelBound
    kernelBound_positive.le (kernelBound_bound e he g hg hs P hP)
    (Eventually.of_forall (fun z => kernel_real e he g hg hs P z.1 z.2)) f

theorem sourceVector_real :
    _root_.Fock.oneParticleConjugation (sourceVector e he g hg hs P hP) =
      sourceVector e he g hg hs P hP := by
  apply Lp.ext
  filter_upwards [_root_.Fock.oneParticleConjugation_ae (sourceVector e he g hg hs P hP),
    sourceVector_ae e he g hg hs P hP] with q hc hq
  rw [hc,hq,sourceCoefficient_real]

end WeakCoupling.Threshold.Operator
