module

public import WeakCoupling.WeightedEquation.Comparison.NormalizedDifference
public import WeakCoupling.WeightedEquation.Comparison.InverseEstimate

/-!
# Comparison

The inverse is applied only after bounding the residual on the zero-momentum solution;
no norm continuity of the whole kernel is used.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Comparison

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (hSmall0 : ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))‖ ≤ 1/2)
    (hSmallP : ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hSmall0 hSmallP in
theorem residual_difference :
    WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP
      (WeightedEquation.Solution.solution e he g hg hs hLower P hP-
        WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))) =
      WeightedEquation.Operator.linftySource e he g hg hs P hP-WeightedEquation.Operator.linftySource e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))-
      g^2 • (WeightedEquation.Operator.linftyOperator e he g hg hs P hP
        (WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)))-
        WeightedEquation.Operator.linftyOperator e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
          (WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)))) := by
  let z0 := WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let M := WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad
  let LP := WeightedEquation.Operator.linftyOperator e he g hg hs P hP
  let L0 := WeightedEquation.Operator.linftyOperator e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  have h0 := WeightedEquation.Solution.solution_equation e he g hg hs hLower CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) hSmall0
  have hP' := WeightedEquation.Solution.solution_equation e he g hg hs hLower CD hCD hquad P hP hSmallP
  have hAction : WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP z0 =
      WeightedEquation.Operator.linftySource e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))+g^2 • (LP z0-L0 z0) := by
    change M z0+g^2 • LP z0 = _
    change M z0+g^2 • L0 z0 = _ at h0
    calc
      _ = (M z0+g^2 • L0 z0)+g^2 • (LP z0-L0 z0) := by rw [smul_sub]; abel
      _ = _ := by rw [h0]
  rw [map_sub,hP',hAction]
  abel

/-- The inverse is applied only after bounding the residual on the 
zero-momentum solution; no norm continuity of the whole kernel is used. -/
theorem solution_comparison_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (_hCD : 0 ≤ CD)
      (_hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))‖ ≤ 1/2 →
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2 →
      ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP-
        WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))‖ ≤ C*‖P‖ := by
  obtain ⟨A,hA,hChi⟩ := linftySource_difference_uniform
  obtain ⟨B,hB,hKernel⟩ := linftyOperator_solution_difference_uniform
  refine ⟨(8/3 : ℝ)*(A+B),by positivity,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP
  let z0 := WeightedEquation.Solution.solution e he g hg hs hLower 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let zP := WeightedEquation.Solution.solution e he g hg hs hLower P hP
  let d := WeightedEquation.Operator.linftyOperator e he g hg hs P hP z0-
    WeightedEquation.Operator.linftyOperator e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) z0
  have hd : ‖d‖ ≤ B*‖P‖ := hKernel e he g hg hs hLower CD hCD hquad hSmall0 P hP
  have hgSq : g^2 ≤ (1 : ℝ) := by nlinarith [abs_nonneg g,sq_abs g]
  have hgTerm : ‖g^2 • d‖ ≤ B*‖P‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)]
    have h := mul_le_mul hgSq hd (norm_nonneg d) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul] using h
  have hResidual : ‖WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP (zP-z0)‖ ≤
      (A+B)*‖P‖ := by
    rw [residual_difference e he g hg hs hLower CD hCD hquad P hP hSmall0 hSmallP]
    have h := (norm_sub_le (WeightedEquation.Operator.linftySource e he g hg hs P hP-
      WeightedEquation.Operator.linftySource e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))) (g^2 • d)).trans
      (add_le_add (hChi e he g hg hs P hP) hgTerm)
    exact h.trans_eq (by ring)
  have h := aPriori_norm e he g hg hs hLower CD hCD hquad P hP hSmallP (zP-z0)
  exact h.trans ((mul_le_mul_of_nonneg_left hResidual (by norm_num : (0 : ℝ) ≤ 8/3)).trans_eq (by ring))

end WeakCoupling.WeightedEquation.Comparison
