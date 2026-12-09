module

public import WeakCoupling.WeightedEquation.Estimates.InverseIntegrals
public import WeakCoupling.WeightedEquation.Estimates.ProductDifference

/-!
# Source Comparison

The critical linear momentum gain for the inverse-response scalar.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Estimates

/-- The critical linear momentum gain for the inverse-response scalar. -/
theorem n_comparison_uniform : ∃ CN : ℝ, 0 < CN ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2 →
      ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (by simp)-1‖ ≤ 1/2 →
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2 →
      ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2 →
      |n e he g hg hs CD hCD hquad P hP-
        n e he g hg hs CD hCD hquad 0 (by simp)| ≤ CN*g^2*‖P‖ := by
  obtain ⟨C,hC,hProduct⟩ := psi_eta_product_difference_uniform
  obtain ⟨CI,hCI,hMom⟩ := WeightedEquation.Operator.kernelDensity_integral_uniform
  obtain ⟨CDiff,hCDiff,hMoving,_⟩ := Analysis.Measure.moving_singularity_estimates
  refine ⟨C*(CI+CDiff),by positivity,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall0 hN0 P hP hSmallP hNP
  let fP := fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs P q*WeightedEquation.Solution.eta e he g hg hs hLower P hP q
  let f0 := fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs 0 q*WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q
  have hIP := n_integral e he g hg hs hLower CD hCD hquad P hP hSmallP hNP
  have hI0 := n_integral e he g hg hs hLower CD hCD hquad 0 (by simp) hSmall0 hN0
  let D := fun q : Fock.Momentum => ‖P‖*WeightedEquation.Operator.kernelDensity P q+Analysis.Measure.weightedMuDifference P q
  have hID : Integrable D volume :=
    ((WeightedEquation.Operator.kernelDensity_integrable P hP).const_mul ‖P‖).add (hMoving P hP).2.1
  have hBound : ∀ᵐ q ∂volume,
      ‖fP q*Analysis.Measure.muDensity P q-f0 q*Analysis.Measure.muDensity 0 q‖ ≤ C*D q := by
    filter_upwards [hProduct e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP] with q hq
    have h1 := mul_le_mul_of_nonneg_right hq.1 (Analysis.Measure.muDensity_nonneg P q)
    have h2 := mul_le_mul_of_nonneg_right hq.2 (abs_nonneg (Analysis.Measure.muDensity P q-Analysis.Measure.muDensity 0 q))
    have hsplit : fP q*Analysis.Measure.muDensity P q-f0 q*Analysis.Measure.muDensity 0 q =
        (fP q-f0 q)*Analysis.Measure.muDensity P q+f0 q*(Analysis.Measure.muDensity P q-Analysis.Measure.muDensity 0 q) := by ring
    rw [hsplit,Real.norm_eq_abs]
    have ht := abs_add_le ((fP q-f0 q)*Analysis.Measure.muDensity P q) (f0 q*(Analysis.Measure.muDensity P q-Analysis.Measure.muDensity 0 q))
    rw [abs_mul,abs_of_nonneg (Analysis.Measure.muDensity_nonneg P q),abs_mul] at ht
    exact ht.trans ((add_le_add h1 h2).trans_eq (by
      dsimp only [D,WeightedEquation.Operator.kernelDensity,Analysis.Measure.weightedMuDifference]
      ring))
  have hNorm := norm_integral_le_of_norm_le (hID.const_mul C) hBound
  have hIntD : (∫ q : Fock.Momentum,D q) ≤ (CI+CDiff)*‖P‖ := by
    have hAdd := integral_add ((WeightedEquation.Operator.kernelDensity_integrable P hP).const_mul ‖P‖) (hMoving P hP).2.1
    have hEq : (∫ q : Fock.Momentum,D q) = ‖P‖*(∫ q : Fock.Momentum,WeightedEquation.Operator.kernelDensity P q)+
        (∫ q : Fock.Momentum,Analysis.Measure.weightedMuDifference P q) := by
      simpa only [D,Pi.add_def,integral_const_mul] using! hAdd
    rw [hEq]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hMom P hP) (norm_nonneg P))
      (hMoving P hP).2.2).trans_eq (by ring)
  have hEqDiff : (∫ q : Fock.Momentum,fP q*Analysis.Measure.muDensity P q)-(∫ q : Fock.Momentum,f0 q*Analysis.Measure.muDensity 0 q) =
      ∫ q : Fock.Momentum,fP q*Analysis.Measure.muDensity P q-f0 q*Analysis.Measure.muDensity 0 q := by
    exact (integral_sub hIP.1 hI0.1).symm
  have hDiff : |(∫ q : Fock.Momentum,fP q*Analysis.Measure.muDensity P q)-(∫ q : Fock.Momentum,f0 q*Analysis.Measure.muDensity 0 q)| ≤
      C*(CI+CDiff)*‖P‖ := by
    rw [hEqDiff]
    have h : ‖∫ q : Fock.Momentum,fP q*Analysis.Measure.muDensity P q-f0 q*Analysis.Measure.muDensity 0 q‖ ≤ C*(∫ q : Fock.Momentum,D q) := by
      simpa only [integral_const_mul] using hNorm
    exact h.trans ((mul_le_mul_of_nonneg_left hIntD hC.le).trans_eq (by ring))
  rw [hIP.2,hI0.2,←mul_sub,abs_mul,abs_of_nonneg (sq_nonneg g)]
  exact (mul_le_mul_of_nonneg_left hDiff (sq_nonneg g)).trans_eq (by ring)

end WeakCoupling.WeightedEquation.Estimates
