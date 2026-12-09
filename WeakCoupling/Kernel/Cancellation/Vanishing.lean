module

public import WeakCoupling.Kernel.Regularity.KernelSymmetry
public import WeakCoupling.Kernel.Regularity.KernelReflection

/-!
# Vanishing

The remainder is the double difference in the two vector slots. Cancellation estimates
for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem remainderKernel_right_zero (P q : Fock.Momentum) : Kernel.Regularity.remainderKernel e he g hg hs P q 0 = 0 := by
  unfold Kernel.Regularity.remainderKernel Kernel.Regularity.psi Kernel.Regularity.constant
  ring

theorem remainderKernel_symmetric (P q r : Fock.Momentum) :
    Kernel.Regularity.remainderKernel e he g hg hs P q r = Kernel.Regularity.remainderKernel e he g hg hs P r q := by
  unfold Kernel.Regularity.remainderKernel
  rw [Kernel.Regularity.c_symmetric e he g hg hs P q r]
  ring

theorem remainderKernel_left_zero (P r : Fock.Momentum) : Kernel.Regularity.remainderKernel e he g hg hs P 0 r = 0 := by
  rw [remainderKernel_symmetric,remainderKernel_right_zero]

theorem psi_zeroMomentum_even : Function.Even (Kernel.Regularity.psi e he g hg hs 0) := by
  intro q
  have h := Kernel.Regularity.psi_reflection e he g hg hs 0 q
  simpa only [neg_zero] using h

theorem remainderKernel_reflection (P q r : Fock.Momentum) :
    Kernel.Regularity.remainderKernel e he g hg hs (-P) (-q) (-r) = Kernel.Regularity.remainderKernel e he g hg hs P q r := by
  unfold Kernel.Regularity.remainderKernel
  rw [Kernel.Regularity.c_reflection,Kernel.Regularity.constant_even,Kernel.Regularity.psi_reflection,Kernel.Regularity.psi_reflection]

/-- The remainder is the double difference in the two vector slots. -/
theorem remainderKernel_double_difference (P q r : Fock.Momentum) :
    Kernel.Regularity.remainderKernel e he g hg hs P q r =
      (Kernel.Construction.thresholdKernelC e he g hg hs P q r).re-(Kernel.Construction.thresholdKernelC e he g hg hs P q 0).re-
        (Kernel.Construction.thresholdKernelC e he g hg hs P 0 r).re+(Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re := by
  unfold Kernel.Regularity.remainderKernel Kernel.Regularity.psi Kernel.Regularity.constant
  rw [Kernel.Regularity.c_symmetric e he g hg hs P 0 r]
  ring

end WeakCoupling.Kernel.Cancellation
