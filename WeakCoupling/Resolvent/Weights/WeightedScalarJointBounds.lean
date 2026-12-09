module

public import WeakCoupling.Resolvent.Weights.ScalarJointBounds
public import WeakCoupling.Resolvent.Weights.WeightedScalarRemainder

/-!
# Joint bounds in a fixed weighted space

Normalizing the derivative symbols by a fixed reference weight gives locally uniform total-derivative and Lipschitz bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

theorem auxiliaryFixedWeightJetChart_hasFDerivAt (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (K : Fock.Configuration m) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ => Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart is n e q m K)
      (Analysis.Calculus.coordinateDerivative 3 (fun i => Resolvent.Auxiliary.weight n e p0 m K*
        auxiliaryInverseWeightJetChart (i::is) n e p m K)) p := by
  apply Analysis.Calculus.continuousCoordinatePartials_hasFDerivAt 3 _
    (fun q i => Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart (i::is) n e q m K)
    Set.univ isOpen_univ
  · intro i
    exact (continuous_const.mul
      (auxiliaryInverseWeightJetChart_contDiff (i::is) n m e he K 0).continuous).continuousOn
  · intro q _ i
    exact (auxiliaryInverseWeightJetChart_hasDerivAt_update is n m e he q K i).const_mul _
  · exact Set.mem_univ p

theorem auxiliaryFixedWeightJetChart_joint_lipschitzOn (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (K : Fock.Configuration m)
    (p q r : Fin 3 → ℝ) (hq : q ∈ Metric.closedBall p 1) (hr : r ∈ Metric.closedBall p 1) :
    |Resolvent.Auxiliary.weight n e p0 m K*(auxiliaryInverseWeightJetChart is n e r m K-
      auxiliaryInverseWeightJetChart is n e q m K)| ≤
      (‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*
        (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm))*‖r-q‖ := by
  let L : (Fin 3 → ℝ) →L[ℝ] Fock.Momentum :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let C := Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*(1+‖p0-L p‖+‖L‖)
  have hcoef := Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (is.length+1)
  have hC : 0 ≤ C := mul_nonneg hcoef (by positivity)
  have hbound (u : Fin 3 → ℝ) (hu : u ∈ Metric.closedBall p 1) :
      ‖Analysis.Calculus.coordinateDerivative 3 (fun i => Resolvent.Auxiliary.weight n e p0 m K*
        auxiliaryInverseWeightJetChart (i::is) n e u m K)‖ ≤
        ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*C := by
    have hu' : ‖u-p‖ ≤ 1 := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hu
    have hdelta : ‖L u-L p‖ ≤ ‖L‖ := by
      calc
        _ = ‖L (u-p)‖ := by rw [map_sub]
        _ ≤ ‖L‖*‖u-p‖ := L.le_opNorm _
        _ ≤ ‖L‖ := by nlinarith [norm_nonneg L]
    have htri := norm_sub_le_norm_sub_add_norm_sub p0 (L p) (L u)
    rw [norm_sub_rev (L p)] at htri
    have htuple : ‖(fun i : Fin 3 => Resolvent.Auxiliary.weight n e p0 m K*
        auxiliaryInverseWeightJetChart (i::is) n e u m K)‖ ≤ C := by
      apply (pi_norm_le_iff_of_nonneg hC).mpr
      intro i
      have h := auxiliaryInverseWeightJet_fixed_weight_bound (i::is) n m e he p0 (L u) K
      have h' : ‖Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart (i::is) n e u m K‖ ≤
          Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*(1+‖p0-L u‖) := by
        simpa only [L,auxiliaryInverseWeightJetChart,List.length_cons,Real.norm_eq_abs] using! h
      exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hcoef)
    exact ((Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left htuple (norm_nonneg _))
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u (_ : u ∈ Metric.closedBall p 1) =>
      (auxiliaryFixedWeightJetChart_hasFDerivAt is n m e p0 he K u).hasFDerivWithinAt)
    hbound (convex_closedBall p 1) hq hr
  have heq : Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart is n e r m K-
      Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart is n e q m K =
        Resolvent.Auxiliary.weight n e p0 m K*(auxiliaryInverseWeightJetChart is n e r m K-
          auxiliaryInverseWeightJetChart is n e q m K) := by ring
  rw [heq] at h
  simpa only [Real.norm_eq_abs,C,L,euclideanChartInverseNorm,mul_assoc] using! h

end WeakCoupling.Resolvent.Weights
