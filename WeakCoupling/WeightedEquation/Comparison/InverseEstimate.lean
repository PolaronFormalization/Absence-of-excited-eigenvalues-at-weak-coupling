module

public import WeakCoupling.WeightedEquation.Solution.Existence

/-!
# Inverse Estimate

The original equation has inverse bound 8/3, distinct from the normalized bound 2.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.WeightedEquation.Comparison

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

theorem preconditioned (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
      (WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f) =
        (1+WeightedEquation.Solution.perturbation e he g hg hs hLower P hP) f := by
  change WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
      (WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad f+
        g^2 • WeightedEquation.Operator.linftyOperator e he g hg hs P hP f) =
      f+g^2 • WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
        (WeightedEquation.Operator.linftyOperator e he g hg hs P hP f)
  rw [map_add,map_smul,WeightedEquation.Solution.multiplier_inverse_left]

theorem unpreconditioned (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad
      ((1+WeightedEquation.Solution.perturbation e he g hg hs hLower P hP) f) =
        WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f := by
  change WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad
      (f+g^2 • WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
        (WeightedEquation.Operator.linftyOperator e he g hg hs P hP f)) =
      WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad f+
        g^2 • WeightedEquation.Operator.linftyOperator e he g hg hs P hP f
  rw [map_add,map_smul,WeightedEquation.Solution.multiplier_inverse_right]

variable (hSmall : ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hSmall in
theorem solutionMap_left (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Solution.solutionMap e he g hg hs hLower P hP
      (WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f) = f := by
  let N := WeightedEquation.Solution.normalizedInverse e he g hg hs hLower P hP
  have h := congrArg (fun A : Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) => A f)
    (WeightedEquation.Solution.normalizedInverse_spec e he g hg hs hLower P hP hSmall).1
  have hN : N ((1+WeightedEquation.Solution.perturbation e he g hg hs hLower P hP) f) = f := by
    simpa only [mul_apply_eq_comp,one_apply_eq_self] using h
  change N (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
    (WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f)) = f
  rw [preconditioned]
  exact hN

include hSmall in
theorem solutionMap_right (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP
      (WeightedEquation.Solution.solutionMap e he g hg hs hLower P hP f) = f := by
  let N := WeightedEquation.Solution.normalizedInverse e he g hg hs hLower P hP
  let I := WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
  let M := WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad
  have h := congrArg (fun A : Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) => A (I f))
    (WeightedEquation.Solution.normalizedInverse_spec e he g hg hs hLower P hP hSmall).2.1
  have hN : (1+WeightedEquation.Solution.perturbation e he g hg hs hLower P hP) (N (I f)) = I f := by
    simpa only [mul_apply_eq_comp,one_apply_eq_self] using h
  have hM : M ((1+WeightedEquation.Solution.perturbation e he g hg hs hLower P hP) (N (I f))) = f :=
    (congrArg M hN).trans (WeightedEquation.Solution.multiplier_inverse_right e he g hg hs hLower CD hCD hquad f)
  exact (unpreconditioned e he g hg hs hLower CD hCD hquad P hP (N (I f))).symm.trans hM

include hSmall in
/-- The original equation has inverse bound 8/3, distinct from the normalized bound 2. -/
theorem aPriori_norm (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    ‖f‖ ≤ (8/3 : ℝ)*‖WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f‖ := by
  have hleft := solutionMap_left e he g hg hs hLower CD hCD hquad P hP hSmall f
  calc
    ‖f‖ = ‖WeightedEquation.Solution.solutionMap e he g hg hs hLower P hP
        (WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f)‖ := congrArg norm hleft.symm
    _ ≤ ‖WeightedEquation.Solution.solutionMap e he g hg hs hLower P hP‖*
        ‖WeightedEquation.Solution.operator e he g hg hs CD hCD hquad P hP f‖ :=
      (WeightedEquation.Solution.solutionMap e he g hg hs hLower P hP).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (WeightedEquation.Solution.solutionMap_norm_le e he g hg hs hLower P hP hSmall) (norm_nonneg _)

end WeakCoupling.WeightedEquation.Comparison
