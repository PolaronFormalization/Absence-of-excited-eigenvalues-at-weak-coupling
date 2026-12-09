module

public import WeakCoupling.Resolvent.Weights.AuxiliarySymbolDerivatives
public import WeakCoupling.Analysis.Calculus.TotalDerivative

/-!
# Joint bounds for scalar weight derivatives

Coordinate derivatives assemble into a total derivative of the scalar weight symbols. Its norm bound gives a uniform Lipschitz estimate in the momentum coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

theorem auxiliaryInverseWeightJetChart_hasFDerivAt (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (he : e ≤ 0) (K : Fock.Configuration m) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ => auxiliaryInverseWeightJetChart is n e q m K)
      (Analysis.Calculus.coordinateDerivative 3 (fun i => auxiliaryInverseWeightJetChart (i::is) n e p m K)) p := by
  apply Analysis.Calculus.continuousCoordinatePartials_hasFDerivAt 3
    (fun q => auxiliaryInverseWeightJetChart is n e q m K)
    (fun q i => auxiliaryInverseWeightJetChart (i::is) n e q m K) Set.univ isOpen_univ
  · intro i
    exact (auxiliaryInverseWeightJetChart_contDiff (i::is) n m e he K 0).continuous.continuousOn
  · intro q _ i
    exact auxiliaryInverseWeightJetChart_hasDerivAt_update is n m e he q K i
  · exact Set.mem_univ p

theorem auxiliaryInverseWeightJetChart_joint_lipschitz
    (is : List (Fin 3)) (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (K : Fock.Configuration m) (p q : Fin 3 → ℝ) :
    |auxiliaryInverseWeightJetChart is n e q m K-auxiliaryInverseWeightJetChart is n e p m K| ≤
      (‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1))*‖q-p‖ := by
  have hbound (u : Fin 3 → ℝ) :
      ‖Analysis.Calculus.coordinateDerivative 3 (fun i => auxiliaryInverseWeightJetChart (i::is) n e u m K)‖ ≤
        ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1) := by
    have htuple : ‖(fun i : Fin 3 => auxiliaryInverseWeightJetChart (i::is) n e u m K)‖ ≤
        Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1) := by
      apply (pi_norm_le_iff_of_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (is.length+1))).mpr
      intro i
      simpa only [auxiliaryInverseWeightJetChart,List.length_cons,Real.norm_eq_abs] using
        auxiliaryInverseWeightJet_bound (i::is) n m e ((EuclideanSpace.equiv (Fin 3) ℝ).symm u) he K
    exact ((Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left htuple (norm_nonneg _))
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u (_ : u ∈ (Set.univ : Set (Fin 3 → ℝ))) =>
      (auxiliaryInverseWeightJetChart_hasFDerivAt is n m e he K u).hasFDerivWithinAt)
    (fun u (_ : u ∈ (Set.univ : Set (Fin 3 → ℝ))) => hbound u)
    (convex_univ : Convex ℝ (Set.univ : Set (Fin 3 → ℝ))) (Set.mem_univ p) (Set.mem_univ q)
  simpa only [Real.norm_eq_abs] using h

end WeakCoupling.Resolvent.Weights
