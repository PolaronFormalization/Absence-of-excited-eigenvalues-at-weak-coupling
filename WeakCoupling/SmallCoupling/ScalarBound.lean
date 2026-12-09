module

public import WeakCoupling.SmallCoupling.Absorption
public import WeakCoupling.WeightedEquation.Estimates.Scalars
public import WeakCoupling.Analysis.Positivity.ScalarCriterion
public import WeakCoupling.Kernel.Cancellation.Bounds

/-!
# Scalar Bound

The selected coupling range gives a strictly positive margin in the scalar inequality
used for threshold positivity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.SmallCoupling

/-- The selected coupling cutoff gives a positive margin in the scalar inequality. -/
theorem scalar_margin (I K : ℝ) (_hI : 1 ≤ I) (_hK : 1 ≤ K)
    (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hWeighted : WeightedEquation.Estimates.ScalarEstimates (linearResponseBound I K) (quadraticResponseBound I K) (sourceResponseBound I K)
      CD e he g hg hs hLower hCD hquad)
    (hKernel : Kernel.Cancellation.CancellationBounds K e he g hg hs)
    (hSat : WeightedEquation.Estimates.n e he g hg hs CD hCD hquad 0 (by simp) = Kernel.Regularity.constant e he g hg hs 0)
    (hCa : commonBound I K*|g| ≤ 1/4) :
    ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (hP0 : P ≠ 0),
      1+WeightedEquation.Estimates.u e he g hg hs CD hCD hquad P hP hP0 ≠ 0 ∧
      (220/256 : ℝ) ≤ ‖1+WeightedEquation.Estimates.u e he g hg hs CD hCD hquad P hP hP0‖^2+
        WeightedEquation.Estimates.t e he g hg hs CD hCD hquad P hP hP0*
          (Kernel.Regularity.constant e he g hg hs P-WeightedEquation.Estimates.n e he g hg hs CD hCD hquad P hP) := by
  let C := commonBound I K
  obtain ⟨hC,hKC,hUC,hTC,hNC⟩ := commonC_dominance I K
  intro P hP hP0
  have hr : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  obtain ⟨_hIntegral,_hReal,hU,_hTReal,hT0,hTBound⟩ := hWeighted.2.2.2 P hP hP0
  have hDiff : |Kernel.Regularity.constant e he g hg hs P-WeightedEquation.Estimates.n e he g hg hs CD hCD hquad P hP| ≤
      C*(‖P‖^2+|g|^2*‖P‖) := by
    calc
      _ = |(Kernel.Regularity.constant e he g hg hs P-Kernel.Regularity.constant e he g hg hs 0)+
          (WeightedEquation.Estimates.n e he g hg hs CD hCD hquad 0 (by simp)-
            WeightedEquation.Estimates.n e he g hg hs CD hCD hquad P hP)| := by rw [hSat]; congr 1; ring
      _ ≤ |Kernel.Regularity.constant e he g hg hs P-Kernel.Regularity.constant e he g hg hs 0|+
          |WeightedEquation.Estimates.n e he g hg hs CD hCD hquad 0 (by simp)-
            WeightedEquation.Estimates.n e he g hg hs CD hCD hquad P hP| := abs_add_le _ _
      _ ≤ K*‖P‖^2+sourceResponseBound I K*g^2*‖P‖ := add_le_add (hKernel.1 P hP).1
        (by simpa only [abs_sub_comm] using hWeighted.2.2.1 P hP)
      _ ≤ C*‖P‖^2+C*g^2*‖P‖ := add_le_add
        (mul_le_mul_of_nonneg_right hKC (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC (sq_nonneg g)) hr.le)
      _ = _ := by rw [sq_abs]; ring
  have hU' : ‖WeightedEquation.Estimates.u e he g hg hs CD hCD hquad P hP hP0‖ ≤ C*|g|^2 := by
    rw [sq_abs]
    exact hU.trans (mul_le_mul_of_nonneg_right hUC (sq_nonneg g))
  have hTr : WeightedEquation.Estimates.t e he g hg hs CD hCD hquad P hP hP0*‖P‖ ≤ C*|g|^2 := by
    rw [sq_abs]
    exact ((le_div_iff₀ hr).mp hTBound).trans (mul_le_mul_of_nonneg_right hTC (sq_nonneg g))
  exact Analysis.Positivity.scalar_criterion C |g| ‖P‖
    (WeightedEquation.Estimates.t e he g hg hs CD hCD hquad P hP hP0)
    (Kernel.Regularity.constant e he g hg hs P-WeightedEquation.Estimates.n e he g hg hs CD hCD hquad P hP)
    (WeightedEquation.Estimates.u e he g hg hs CD hCD hquad P hP hP0)
    hC (abs_nonneg g) hCa hr hP hU' hT0 hTr hDiff

end WeakCoupling.SmallCoupling
