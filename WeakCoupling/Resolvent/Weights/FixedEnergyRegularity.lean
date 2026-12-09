module

public import WeakCoupling.Resolvent.Weights.FixedEnergyDerivative
public import WeakCoupling.Resolvent.Weights.WeightedScalarJointBounds
public import WeakCoupling.Analysis.WeightCalculus.CoordinateJets

/-!
# Smooth inverse weights in a fixed energy space

Local multiplier estimates give joint operator-norm continuity and three continuous derivatives of the fixed-target inverse-weight family.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance fixedEnergyRegularityHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance fixedEnergyRegularityEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fixedEnergyRegularityEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance fixedEnergyRegularityEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance fixedEnergyRegularityEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem auxiliaryFixedEnergyJetChartCoordinates_joint_lipschitzOn
    (is : List (Fin 3)) (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0)
    (p q r : Fin 3 → ℝ) (hq : q ∈ Metric.closedBall p 1) (hr : r ∈ Metric.closedBall p 1) :
    ‖auxiliaryFixedEnergyJetChartCoordinates n e p0 he is r-
      auxiliaryFixedEnergyJetChartCoordinates n e p0 he is q‖ ≤
      (‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*
        (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm))*‖r-q‖ := by
  let C := ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*
    (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm)
  have hE : 0 ≤ euclideanChartInverseNorm :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.opNorm_nonneg
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg
    (Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).opNorm_nonneg
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)) (by positivity)
  let a : (Fin 3 → ℝ) → ∀ m, Fock.Configuration m → ℝ :=
    fun u m K => Resolvent.Auxiliary.weight n e p0 m K*auxiliaryInverseWeightJetChart is n e u m K
  apply operator_norm_le_of_ae_multiplier_coordinates
    (Hamiltonian.HighSectorSpace n).subtypeₗᵢ (Hamiltonian.HighSectorSpace n).subtypeₗᵢ _
    (fun m K => ((a r m K-a q m K : ℝ) : ℂ)) (C*‖r-q‖) (mul_nonneg hC (norm_nonneg _))
  · intro m K
    have heq : a r m K-a q m K = Resolvent.Auxiliary.weight n e p0 m K*
        (auxiliaryInverseWeightJetChart is n e r m K-auxiliaryInverseWeightJetChart is n e q m K) := by
      dsimp only [a]; ring
    rw [heq,Complex.norm_real,Real.norm_eq_abs]
    simpa only [C] using! auxiliaryFixedWeightJetChart_joint_lipschitzOn is n m e p0 he K p q r hq hr
  · intro f m
    have h := highOperatorRemainder_ae n
      (auxiliaryFixedEnergyJetChartCoordinates n e p0 he is r)
      (auxiliaryFixedEnergyJetChartCoordinates n e p0 he is q)
      (auxiliaryFixedEnergyJetChartCoordinates n e p0 he is r) 0
      (a r) (a q) (a r)
      (fun f m => auxiliaryFixedEnergyJetChartCoordinates_ae is n m e p0 he r f)
      (fun f m => auxiliaryFixedEnergyJetChartCoordinates_ae is n m e p0 he q f)
      (fun f m => auxiliaryFixedEnergyJetChartCoordinates_ae is n m e p0 he r f) f m
    have hz : (0 : ℝ) • auxiliaryFixedEnergyJetChartCoordinates n e p0 he is r = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change (0 : ℝ) • auxiliaryFixedEnergyJetChartCoordinates n e p0 he is r v = 0
      exact zero_smul ℝ _
    rw [hz,sub_zero] at h
    simpa only [zero_mul,sub_zero] using! h

theorem auxiliaryFixedEnergyJetChartCoordinates_continuous (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    Continuous (auxiliaryFixedEnergyJetChartCoordinates n e p0 he is) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let C := ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1)*
    (1+‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖+euclideanChartInverseNorm)
  have hE : 0 ≤ euclideanChartInverseNorm :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.opNorm_nonneg
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg
    (Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).opNorm_nonneg
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)) (by positivity)
  have hLip : LipschitzOnWith ⟨C,hC⟩ (auxiliaryFixedEnergyJetChartCoordinates n e p0 he is)
      (Metric.closedBall p 1) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro q hq r hr
    simpa only [dist_eq_norm,NNReal.coe_mk,C] using!
      auxiliaryFixedEnergyJetChartCoordinates_joint_lipschitzOn is n e p0 he p r q hr hq
  exact hLip.continuousOn.continuousAt (Metric.closedBall_mem_nhds p (by norm_num))

local instance fixedEnergyRegularityEnergyNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Submodule.normedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he)
local instance fixedEnergyRegularityEnergyMapNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fixedEnergyRegularityEnergyMapRealNormedSpace (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance fixedEnergyRegularityEnergyMapRealBoundedSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.toIsBoundedSMul
local instance fixedEnergyRegularityEnergyMapRealContinuousSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  IsBoundedSMul.continuousSMul

theorem auxiliaryFixedEnergyWeightJetChart_continuous (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    Continuous (auxiliaryFixedEnergyWeightJetChart n e p0 he is) := by
  let L : (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) →L[ℝ]
      (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
    ((ContinuousLinearMap.compL ℂ (Hamiltonian.HighSectorSpace n) (Hamiltonian.HighSectorSpace n)
      (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he))
      (Resolvent.Auxiliary.freeInverseEnergy n e p0 he).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  have hc := L.continuous.comp (auxiliaryFixedEnergyJetChartCoordinates_continuous is n e p0 he)
  apply hc.congr
  intro q
  apply ContinuousLinearMap.ext
  intro f
  change (Resolvent.Auxiliary.energyCoordinates n e p0 he).symm
    ((Resolvent.Auxiliary.energyCoordinates n e p0 he) (auxiliaryFixedEnergyWeightJetChart n e p0 he is q f)) = _
  exact (Resolvent.Auxiliary.energyCoordinates n e p0 he).symm_apply_apply _

theorem auxiliaryFixedEnergyWeightJetChart_contDiff (is : List (Fin 3))
    (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (k : ℕ) :
    ContDiff ℝ k (auxiliaryFixedEnergyWeightJetChart n e p0 he is) := by
  apply contDiffOn_univ.mp
  apply Analysis.WeightCalculus.contDiffOn_of_continuousCoordinateJets (auxiliaryFixedEnergyWeightJetChart n e p0 he)
    (is.length+k) Set.univ isOpen_univ
  · intro js _
    exact (auxiliaryFixedEnergyWeightJetChart_continuous js n e p0 he).continuousOn
  · intro js _ p _ i
    exact auxiliaryFixedEnergyWeightJetChart_hasDerivAt_update js n e p0 he p i
  · exact le_rfl

theorem auxiliaryFixedEnergyWeightJet_zero_contDiff (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => auxiliaryFixedEnergyWeightJet [] n e p0 p he) := by
  have h := (auxiliaryFixedEnergyWeightJetChart_contDiff [] n e p0 he 3).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
  simpa only [Function.comp_def,auxiliaryFixedEnergyWeightJetChart,
    ContinuousLinearEquiv.symm_apply_apply] using! h

end WeakCoupling.Resolvent.Weights
