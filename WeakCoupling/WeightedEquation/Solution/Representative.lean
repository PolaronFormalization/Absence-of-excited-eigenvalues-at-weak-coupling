module

public import WeakCoupling.WeightedEquation.Solution.Eta

/-!
# Representative

The weighted solution has a measurable representative defined by its integral equation.
This representative satisfies the equation pointwise and vanishes at zero.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Solution

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum)

/-- The same raw eta integral is AE strongly measurable without any
pointwise choice or alteration of its input. -/
theorem etaIntegral_aestronglyMeasurable (eta : Fock.Momentum → ℝ)
    (hEta : AEStronglyMeasurable eta volume) :
    AEStronglyMeasurable (WeightedEquation.Operator.etaIntegral e he g hg hs P eta) volume := by
  have hMu : Measurable (fun qr : Fock.Momentum × Fock.Momentum => Analysis.Measure.muDensity P qr.2) :=
    (Analysis.Measure.muDensity_measurable P).comp measurable_snd
  have hm : AEStronglyMeasurable
      (fun qr : Fock.Momentum × Fock.Momentum => Kernel.Regularity.remainderKernel e he g hg hs P qr.1 qr.2*Analysis.Measure.muDensity P qr.2*eta qr.2)
      (volume.prod volume) :=
    ((Threshold.Operator.remainderKernel_measurable e he g hg hs P).mul hMu).aestronglyMeasurable.mul hEta.comp_snd
  exact hm.integral_prod_right'

variable (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (hP : ‖P‖ ≤ 1/4)

/-- The manuscript's convenient representative, defined by its integral. -/
def etaPrime (q : Fock.Momentum) : ℝ :=
  (Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹*
    (Kernel.Regularity.psi e he g hg hs P q-g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P
      (eta e he g hg hs hLower P hP) q)

theorem etaPrime_aestronglyMeasurable :
    AEStronglyMeasurable (etaPrime e he g hg hs P hLower hP) volume := by
  have hm : AEStronglyMeasurable
      (fun q : Fock.Momentum => (Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹) volume :=
    (Threshold.Operator.diagonalMultiplier_measurable e he g hg hs).inv.aestronglyMeasurable
  have hi := etaIntegral_aestronglyMeasurable e he g hg hs P
    (eta e he g hg hs hLower P hP)
    (eta_aestronglyMeasurable e he g hg hs hLower P hP)
  exact hm.mul ((Threshold.Operator.kernelPsi_measurable e he g hg hs P).aestronglyMeasurable.sub (hi.const_mul (g^2)))

theorem etaPrime_zero : etaPrime e he g hg hs P hLower hP 0 = 0 := by
  simp only [etaPrime,Kernel.Regularity.psi_zero,WeightedEquation.Operator.etaIntegral_zero,mul_zero,sub_self]

variable (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hSmall : ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hCD hquad hSmall in
theorem etaPrime_ae :
    etaPrime e he g hg hs P hLower hP =ᵐ[volume]
      eta e he g hg hs hLower P hP := by
  filter_upwards [eta_equation_ae e he g hg hs hLower P hP CD hCD hquad hSmall] with q hq
  have hn : Threshold.Operator.diagonalMultiplier e he g hg hs q ≠ 0 := by have h := hLower q; linarith
  have hsolve : Kernel.Regularity.psi e he g hg hs P q-g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P
      (eta e he g hg hs hLower P hP) q =
      Threshold.Operator.diagonalMultiplier e he g hg hs q*eta e he g hg hs hLower P hP q := by linarith
  rw [etaPrime,hsolve,←mul_assoc,inv_mul_cancel₀ hn,one_mul]

include hCD hquad hSmall in
theorem etaPrime_integral_eq (q : Fock.Momentum) :
    WeightedEquation.Operator.etaIntegral e he g hg hs P (etaPrime e he g hg hs P hLower hP) q =
      WeightedEquation.Operator.etaIntegral e he g hg hs P (eta e he g hg hs hLower P hP) q :=
  WeightedEquation.Operator.etaIntegral_congr_ae e he g hg hs P _ _
    (etaPrime_ae e he g hg hs P hLower hP CD hCD hquad hSmall) q

include hCD hquad hSmall in
theorem etaPrime_equation (q : Fock.Momentum) :
    Threshold.Operator.diagonalMultiplier e he g hg hs q*etaPrime e he g hg hs P hLower hP q+
      g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P (etaPrime e he g hg hs P hLower hP) q =
        Kernel.Regularity.psi e he g hg hs P q := by
  rw [etaPrime_integral_eq e he g hg hs P hLower hP CD hCD hquad hSmall]
  unfold etaPrime
  have hn : Threshold.Operator.diagonalMultiplier e he g hg hs q ≠ 0 := by have h := hLower q; linarith
  rw [←mul_assoc,mul_inv_cancel₀ hn,one_mul]
  ring

end WeakCoupling.WeightedEquation.Solution
