module

public import WeakCoupling.Resolvent.Weights.PhysicalDerivative
public import WeakCoupling.Resolvent.Weights.ScalarJointBounds
public import WeakCoupling.Analysis.WeightCalculus.CoordinateJets

/-!
# Smoothness of the physical free inverse

Uniform scalar difference bounds imply operator-norm continuity of the weight derivatives. Their coordinate derivative identities yield three continuous total derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance physicalRegularityHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance physicalRegularityEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance physicalRegularityEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance physicalRegularityEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance physicalRegularityEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem auxiliaryPhysicalWeightJetChart_joint_lipschitz (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (he : e ≤ 0) (p q : Fin 3 → ℝ) :
    ‖auxiliaryPhysicalWeightJetChart n e he is q-auxiliaryPhysicalWeightJetChart n e he is p‖ ≤
      (‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1))*‖q-p‖ := by
  let H := ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)
  have hH : 0 ≤ H := mul_nonneg (Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).opNorm_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)
  apply operator_norm_le_of_ae_multiplier_coordinates
    (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ _
    (fun m K => ((auxiliaryInverseWeightJetChart is n e q m K-
      auxiliaryInverseWeightJetChart is n e p m K : ℝ) : ℂ))
    (H*‖q-p‖) (mul_nonneg hH (norm_nonneg _))
  · intro m K
    simpa only [Complex.norm_real,Real.norm_eq_abs,H] using
      auxiliaryInverseWeightJetChart_joint_lipschitz is n m e he K p q
  · intro f m
    have h := highOperatorRemainder_ae n
      (auxiliaryPhysicalWeightJetChart n e he is q) (auxiliaryPhysicalWeightJetChart n e he is p)
      (auxiliaryPhysicalWeightJetChart n e he is q) 0
      (auxiliaryInverseWeightJetChart is n e q) (auxiliaryInverseWeightJetChart is n e p)
      (auxiliaryInverseWeightJetChart is n e q)
      (fun f m => auxiliaryPhysicalWeightJetChart_ae is n m e he q f)
      (fun f m => auxiliaryPhysicalWeightJetChart_ae is n m e he p f)
      (fun f m => auxiliaryPhysicalWeightJetChart_ae is n m e he q f) f m
    have hz : (0 : ℝ) • auxiliaryPhysicalWeightJetChart n e he is q = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change (0 : ℝ) • auxiliaryPhysicalWeightJetChart n e he is q v = 0
      exact zero_smul ℝ _
    rw [hz,sub_zero] at h
    simpa only [zero_mul,sub_zero] using! h

theorem auxiliaryPhysicalWeightJetChart_continuous (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (he : e ≤ 0) : Continuous (auxiliaryPhysicalWeightJetChart n e he is) := by
  let H := ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)
  have hH : 0 ≤ H := mul_nonneg (Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).opNorm_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)
  have hL : LipschitzWith ⟨H,hH⟩ (auxiliaryPhysicalWeightJetChart n e he is) := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro p q
    simpa only [NNReal.coe_mk,H] using! auxiliaryPhysicalWeightJetChart_joint_lipschitz is n e he q p
  exact hL.continuous

theorem auxiliaryPhysicalWeightJetChart_contDiff (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (he : e ≤ 0) (k : ℕ) :
    ContDiff ℝ k (auxiliaryPhysicalWeightJetChart n e he is) := by
  apply contDiffOn_univ.mp
  apply Analysis.WeightCalculus.contDiffOn_of_continuousCoordinateJets (auxiliaryPhysicalWeightJetChart n e he)
    (is.length+k) Set.univ isOpen_univ
  · intro js _
    exact (auxiliaryPhysicalWeightJetChart_continuous js n e he).continuousOn
  · intro js _ p _ i
    exact auxiliaryPhysicalWeightJetChart_hasDerivAt_update js n e he p i
  · exact le_rfl

theorem auxiliaryPhysicalFreeInverse_contDiff (n : ℕ) (e : ℝ) (he : e ≤ 0) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.physicalFreeInverse n e p he) := by
  have h := (auxiliaryPhysicalWeightJetChart_contDiff [] n e he 3).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
  simpa only [Function.comp_def,auxiliaryPhysicalWeightJetChart,ContinuousLinearEquiv.symm_apply_apply,
    auxiliaryPhysicalWeightJet_nil] using! h

end WeakCoupling.Resolvent.Weights
