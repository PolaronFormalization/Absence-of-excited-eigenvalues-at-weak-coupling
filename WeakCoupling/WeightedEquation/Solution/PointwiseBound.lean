module

public import WeakCoupling.WeightedEquation.Solution.Representative
public import WeakCoupling.WeightedEquation.Solution.Uniform

/-!
# Pointwise Bound

The integral-defined representative of the weighted solution satisfies a pointwise
weighted bound.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Solution

/-- The convenient integral-defined representative has a everywhere
weighted bound, without a pointwise bound on any chosen L-infinity representative. -/
theorem etaPrime_bound_uniform : ∃ CE : ℝ, 0 < CE ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2 → ∀ q : Fock.Momentum,
      |etaPrime e he g hg hs P hLower hP q| ≤ CE*Analysis.Measure.omega q := by
  obtain ⟨CP,hCP,hPsi⟩ := WeightedEquation.Operator.normalizedSource_bound_uniform
  obtain ⟨CZ,hCZ,hZ⟩ := solution_norm_uniform
  obtain ⟨CI,hCI,hI⟩ := WeightedEquation.Operator.etaIntegral_uniform
  refine ⟨(4/3 : ℝ)*(CP+CI*CZ),by positivity,?_⟩
  intro e he g hg hs hLower P hP hSmall q
  have hz := hZ e he g hg hs hLower P hP hSmall
  have hEta : ∀ᵐ r ∂volume, |eta e he g hg hs hLower P hP r| ≤ CZ*Analysis.Measure.omega r := by
    filter_upwards [eta_bound e he g hg hs hLower P hP] with r hr
    exact hr.trans (mul_le_mul_of_nonneg_right hz (Analysis.Measure.omega_nonneg r))
  have hInt := (hI e he g hg hs P hP CZ hCZ.le
    (eta e he g hg hs hLower P hP)
    (eta_aestronglyMeasurable e he g hg hs hLower P hP) hEta q).2
  have hPsiBound : |Kernel.Regularity.psi e he g hg hs P q| ≤ CP*Analysis.Measure.omega q := by
    rw [←omega_normalizedSource e he g hg hs P q,abs_mul,abs_of_nonneg (Analysis.Measure.omega_nonneg q)]
    have hp := hPsi e he g hg hs P q hP
    simpa only [Real.norm_eq_abs,mul_comm] using mul_le_mul_of_nonneg_left hp (Analysis.Measure.omega_nonneg q)
  have hgSq : g^2 ≤ (1 : ℝ) := by nlinarith [abs_nonneg g,sq_abs g]
  have hInner : |Kernel.Regularity.psi e he g hg hs P q-g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P
      (eta e he g hg hs hLower P hP) q| ≤ (CP+CI*CZ)*Analysis.Measure.omega q := by
    have hi : g^2*|WeightedEquation.Operator.etaIntegral e he g hg hs P
        (eta e he g hg hs hLower P hP) q| ≤ CI*CZ*Analysis.Measure.omega q := by
      have hIntAbs : |WeightedEquation.Operator.etaIntegral e he g hg hs P
          (eta e he g hg hs hLower P hP) q| ≤ CI*CZ*Analysis.Measure.omega q := by
        simpa only [Real.norm_eq_abs] using hInt
      have hmul := mul_le_mul hgSq hIntAbs
        (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using hmul
    have ht : |Kernel.Regularity.psi e he g hg hs P q-g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P
        (eta e he g hg hs hLower P hP) q| ≤
        |Kernel.Regularity.psi e he g hg hs P q|+|g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P
          (eta e he g hg hs hLower P hP) q| := by
      simpa only [sub_zero,zero_sub,abs_neg] using
        (abs_sub_le (Kernel.Regularity.psi e he g hg hs P q) 0
          (g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P (eta e he g hg hs hLower P hP) q))
    rw [abs_mul,abs_of_nonneg (sq_nonneg g)] at ht
    exact ht.trans ((add_le_add hPsiBound hi).trans_eq (by ring))
  have hInv : |(Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹| ≤ (4/3 : ℝ) :=
    WeightedEquation.Operator.inverseMultiplierCoefficient_bound e he g hg hs hLower q
  unfold etaPrime
  rw [abs_mul]
  have h := mul_le_mul hInv hInner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4/3)
  simpa only [mul_assoc] using h

end WeakCoupling.WeightedEquation.Solution
