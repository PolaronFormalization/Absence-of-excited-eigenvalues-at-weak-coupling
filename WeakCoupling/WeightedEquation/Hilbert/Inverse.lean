module

public import WeakCoupling.WeightedEquation.Hilbert.KernelAction
public import WeakCoupling.Threshold.Operator.Inverse

/-!
# Inverse

Multiplying the weighted equation by its physical weight yields the Hilbert-space
equation for the bounded threshold operator.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Hilbert

private theorem scalar_equation (m v g w I psi : ℝ) (h : m*v+g^2*I = psi) :
    (m : ℂ)*((g : ℂ)*(w : ℂ)*(v : ℂ))+
      ((g^2 : ℝ) : ℂ)*((g : ℂ)*(w : ℂ)*(I : ℂ)) =
        (g : ℂ)*(w : ℂ)*(psi : ℂ) := by
  have hc : (m : ℂ)*(v : ℂ)+(g : ℂ)^2*(I : ℂ) = (psi : ℂ) := by
    simpa only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow] using
      congrArg (fun a : ℝ => (a : ℂ)) h
  calc
    _ = (g : ℂ)*(w : ℂ)*((m : ℂ)*(v : ℂ)+(g : ℂ)^2*(I : ℂ)) := by
      rw [Complex.ofReal_pow]
      ring
    _ = _ := congrArg (fun a : ℂ => (g : ℂ)*(w : ℂ)*a) hc

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (eta : Fock.Momentum → ℝ)
    (hEta : AEStronglyMeasurable eta volume) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ᵐ q ∂volume, |eta q| ≤ M*Analysis.Measure.omega q)
    (hEquation : ∀ᵐ q ∂volume,
      Threshold.Operator.diagonalMultiplier e he g hg hs q*eta q+
        g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P eta q = Kernel.Regularity.psi e he g hg hs P q)

include hM hEquation in
/-- Multiplication of the weighted equation yields the Bx=b. -/
theorem vector_hilbertOperator :
    Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
      (vector g P hP eta hEta M hBound) =
        Threshold.Operator.sourceVector e he g hg hs P hP := by
  apply Lp.ext
  filter_upwards [Threshold.Operator.hilbertOperator_ae e he g hg hs CD hCD hquad P hP
      (vector g P hP eta hEta M hBound),
    vector_ae g P hP eta hEta M hBound,
    Threshold.Operator.sourceVector_ae e he g hg hs P hP,hEquation] with q hb hx hsource hq
  rw [hb,hx,(vector_kernel_row e he g hg hs P hP eta hEta M hM hBound q).2.2,hsource]
  exact scalar_equation (Threshold.Operator.diagonalMultiplier e he g hg hs q) (eta q) g (Analysis.Measure.wDensity P q)
    (WeightedEquation.Operator.etaIntegral e he g hg hs P eta q) (Kernel.Regularity.psi e he g hg hs P q) hq

include hM hEquation in
theorem vector_eq_inverse
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2) :
    vector g P hP eta hEta M hBound =
      Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
        (Threshold.Operator.sourceVector e he g hg hs P hP) := by
  let x := vector g P hP eta hEta M hBound
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
  let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
  have hleft := (Threshold.Operator.hilbertInverse_spec e he g hg hs CD hCD hquad P hP hN).1
  have h := congrArg (fun T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => T x) hleft
  have hRx : R (B x) = x := by
    simpa only [mul_apply_eq_comp,one_apply_eq_self] using h
  have hBx := vector_hilbertOperator e he g hg hs CD hCD hquad P hP
    eta hEta M hM hBound hEquation
  rw [hBx] at hRx
  exact hRx.symm

end WeakCoupling.WeightedEquation.Hilbert
