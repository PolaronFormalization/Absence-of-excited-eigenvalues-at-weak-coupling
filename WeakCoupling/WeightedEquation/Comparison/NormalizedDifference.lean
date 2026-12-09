module

public import WeakCoupling.WeightedEquation.Comparison.IntegralDifference

/-!
# Normalized Difference

Only the zero-momentum solution is tested; this is not an operator-norm Lipschitz
estimate on arbitrary L∞ inputs.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Comparison

theorem linftySource_difference_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Operator.linftySource e he g hg hs P hP-WeightedEquation.Operator.linftySource e he g hg hs 0 (by simp)‖ ≤ C*‖P‖ := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.momentumDifferences_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs P hP
  apply WeightedEquation.Operator.linftyReal_norm_le_of_ae_bound _ _ (mul_nonneg hC.le (norm_nonneg P))
  filter_upwards [Lp.coeFn_sub (WeightedEquation.Operator.linftySource e he g hg hs P hP)
      (WeightedEquation.Operator.linftySource e he g hg hs 0 (by simp)),
    WeightedEquation.Operator.linftySource_ae e he g hg hs P hP,WeightedEquation.Operator.linftySource_ae e he g hg hs 0 (by simp)] with q hsub hp hz
  rw [hsub,Pi.sub_apply,hp,hz,Real.norm_eq_abs]
  by_cases hq : q = 0
  · subst q
    rw [WeightedEquation.Operator.normalizedSource_zero,WeightedEquation.Operator.normalizedSource_zero,sub_self,abs_zero]
    positivity
  · have ho : 0 < Analysis.Measure.omega q := lt_min (norm_pos_iff.mpr hq) zero_lt_one
    simp only [WeightedEquation.Operator.normalizedSource,ite_eq_right hq]
    rw [←sub_div,abs_div,abs_of_pos ho]
    exact (div_le_iff₀ ho).mpr ((hB e he g hg hs P hP).1 q)

/-- Only the zero-momentum solution is tested; this is not an
operator-norm Lipschitz estimate on arbitrary L-infinity inputs. -/
theorem linftyOperator_solution_difference_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (hCD : 0 ≤ CD)
      (_hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2 →
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Operator.linftyOperator e he g hg hs P hP (WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp))-
        WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) (WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp))‖ ≤ C*‖P‖ := by
  obtain ⟨CI,hCI,hI⟩ := etaIntegral_difference_uniform
  obtain ⟨CE,hCE,hE⟩ := WeightedEquation.Regularity.eta_zero_quadratic_uniform
  refine ⟨CI*CE,mul_pos hCI hCE,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall P hP
  let z := WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp)
  let eta := WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)
  have hQuad : ∀ᵐ r ∂volume, |eta r| ≤ CE*(Analysis.Measure.omega r)^2 :=
    (hE e he g hg hs hLower CD hCD hquad hSmall).2
  have hInt (q : Fock.Momentum) := hI e he g hg hs P hP CE hCE.le eta
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower 0 (by simp)) hQuad q
  apply WeightedEquation.Operator.linftyReal_norm_le_of_ae_bound _ _ (mul_nonneg (mul_nonneg hCI.le hCE.le) (norm_nonneg P))
  filter_upwards [Lp.coeFn_sub (WeightedEquation.Operator.linftyOperator e he g hg hs P hP z)
      (WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) z),
    WeightedEquation.Operator.linftyOperator_ae e he g hg hs P hP z,WeightedEquation.Operator.linftyOperator_ae e he g hg hs 0 (by simp) z]
      with q hsub hp hz
  rw [hsub,Pi.sub_apply,hp,hz,Real.norm_eq_abs]
  by_cases hq : q = 0
  · subst q
    rw [WeightedEquation.Operator.normalizedIntegral_zero,WeightedEquation.Operator.normalizedIntegral_zero,sub_self,abs_zero]
    positivity
  · have ho : 0 < Analysis.Measure.omega q := lt_min (norm_pos_iff.mpr hq) zero_lt_one
    have hlink : Analysis.Measure.omega q*(WeightedEquation.Operator.normalizedIntegral e he g hg hs P z q-
        WeightedEquation.Operator.normalizedIntegral e he g hg hs 0 z q) =
        WeightedEquation.Operator.etaIntegral e he g hg hs P eta q-WeightedEquation.Operator.etaIntegral e he g hg hs 0 eta q := by
      change Analysis.Measure.omega q*(WeightedEquation.Operator.normalizedIntegral e he g hg hs P z q-
        WeightedEquation.Operator.normalizedIntegral e he g hg hs 0 z q) =
        WeightedEquation.Operator.etaIntegral e he g hg hs P (fun r => Analysis.Measure.omega r*z r) q-
          WeightedEquation.Operator.etaIntegral e he g hg hs 0 (fun r => Analysis.Measure.omega r*z r) q
      rw [WeightedEquation.Operator.etaIntegral_omega_mul,WeightedEquation.Operator.etaIntegral_omega_mul]
      ring
    have h := hInt q
    rw [←hlink,abs_mul,abs_of_pos ho] at h
    apply (mul_le_mul_iff_right₀ ho).mp
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h

end WeakCoupling.WeightedEquation.Comparison
