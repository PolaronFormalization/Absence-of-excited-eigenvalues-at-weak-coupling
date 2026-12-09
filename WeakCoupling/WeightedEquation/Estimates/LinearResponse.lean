module

public import WeakCoupling.WeightedEquation.Estimates.InverseIntegrals
public import WeakCoupling.WeightedEquation.Comparison.Bounds

/-!
# Linear Response

The sharp weighted solution estimate compensates the moving infrared singularity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Estimates

/-- The sharp weighted solution estimate compensates the moving infrared singularity. -/
theorem u_uniform : ∃ CU : ℝ, 0 < CU ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2 →
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2 →
      ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2 →
      ∀ hP0 : P ≠ 0,
      ‖u e he g hg hs CD hCD hquad P hP hP0‖ ≤ CU*g^2 := by
  obtain ⟨CE,hCE,hEta⟩ := WeightedEquation.Comparison.eta_comparison_uniform
  obtain ⟨CI,hCI,hWeighted,_⟩ := Analysis.Measure.moving_singularity_estimates
  refine ⟨CE*CI,mul_pos hCE hCI,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP hNP hP0
  let eta := WeightedEquation.Solution.eta e he g hg hs hLower P hP
  have hdom : ∀ᵐ q ∂volume, ‖eta q*Analysis.Measure.muDensity P q‖ ≤ CE*Analysis.Measure.weightedMuDensity P q := by
    filter_upwards [hEta e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP] with q hq
    have h := mul_le_mul_of_nonneg_right hq.2 (Analysis.Measure.muDensity_nonneg P q)
    simpa only [eta,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Analysis.Measure.muDensity_nonneg P q),
      Analysis.Measure.weightedMuDensity,mul_assoc] using h
  have hn := norm_integral_le_of_norm_le (((hWeighted P hP).1.1).const_mul CE) hdom
  have hInt : |∫ q : Fock.Momentum,eta q*Analysis.Measure.muDensity P q| ≤ CE*CI := by
    have h : |∫ q : Fock.Momentum,eta q*Analysis.Measure.muDensity P q| ≤ CE*(∫ q : Fock.Momentum,Analysis.Measure.weightedMuDensity P q) := by
      simpa only [Real.norm_eq_abs,integral_const_mul] using hn
    exact h.trans (mul_le_mul_of_nonneg_left (hWeighted P hP).1.2 hCE.le)
  rw [(u_integral e he g hg hs hLower CD hCD hquad P hP hSmallP hNP hP0).2,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg g)]
  exact (mul_le_mul_of_nonneg_left hInt (sq_nonneg g)).trans_eq (by ring)

end WeakCoupling.WeightedEquation.Estimates
