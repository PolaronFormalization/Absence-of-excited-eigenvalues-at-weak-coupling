module

public import WeakCoupling.Kernel.Regularity.KernelReality

/-!
# Scalar threshold kernels

The scalar functions J and C are defined from the auxiliary resolvents and ground source. Their denominator separates the vacuum contribution from the high-sector correction.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

/-- The scalar kernel coefficient, distinct from the vacuum Schur scalar. -/
def constant (P : Fock.Momentum) : ℝ := (Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re

def psi (P q : Fock.Momentum) : ℝ :=
  (Kernel.Construction.thresholdKernelC e he g hg hs P q 0).re-constant e he g hg hs P

def remainderKernel (P q r : Fock.Momentum) : ℝ :=
  (Kernel.Construction.thresholdKernelC e he g hg hs P q r).re-constant e he g hg hs P-
    psi e he g hg hs P q-psi e he g hg hs P r

theorem constant_ofReal (P : Fock.Momentum) :
    (constant e he g hg hs P : ℂ) = Kernel.Construction.thresholdKernelC e he g hg hs P 0 0 :=
  c_ofReal_re e he g hg hs P 0 0

theorem psi_ofReal (P q : Fock.Momentum) :
    (psi e he g hg hs P q : ℂ) =
      Kernel.Construction.thresholdKernelC e he g hg hs P q 0-(constant e he g hg hs P : ℂ) := by
  unfold psi
  rw [Complex.ofReal_sub,c_ofReal_re]

theorem remainderKernel_ofReal (P q r : Fock.Momentum) :
    (remainderKernel e he g hg hs P q r : ℂ) =
      Kernel.Construction.thresholdKernelC e he g hg hs P q r-(constant e he g hg hs P : ℂ)-
        (psi e he g hg hs P q : ℂ)-(psi e he g hg hs P r : ℂ) := by
  unfold remainderKernel
  simp only [Complex.ofReal_sub,c_ofReal_re]

theorem c_decomposition (P q r : Fock.Momentum) :
    Kernel.Construction.thresholdKernelC e he g hg hs P q r =
      ((constant e he g hg hs P+psi e he g hg hs P q+
        psi e he g hg hs P r+remainderKernel e he g hg hs P q r : ℝ) : ℂ) := by
  rw [Complex.ofReal_add,Complex.ofReal_add,Complex.ofReal_add,remainderKernel_ofReal]
  ring

theorem psi_zero (P : Fock.Momentum) : psi e he g hg hs P 0 = 0 := by
  exact sub_self _

end WeakCoupling.Kernel.Regularity
