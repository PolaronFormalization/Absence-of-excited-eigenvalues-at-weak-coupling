module

public import WeakCoupling.Resolvent.Weights.PhysicalRegularity
public import WeakCoupling.Resolvent.Weights.FixedEnergyRegularity
public import WeakCoupling.Resolvent.Weights.FixedEnergyPhysical
public import WeakCoupling.Analysis.WeightCalculus.MultiIndexExpansion

/-!
# Mixed derivatives of weight operators

Ordered mixed coordinate derivatives agree with the explicit multiplier derivatives. The identity transfers the scalar derivative bounds to the physical and fixed-target operator families.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance operatorMultiIndexHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance operatorMultiIndexEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance operatorMultiIndexEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance operatorMultiIndexEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance operatorMultiIndexEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

local instance operatorMultiIndexEnergyNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Submodule.normedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he)
local instance operatorMultiIndexEnergyMapNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance operatorMultiIndexEnergyMapRealNormedSpace (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance operatorMultiIndexEnergyMapRealBoundedSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.toIsBoundedSMul
local instance operatorMultiIndexEnergyMapRealContinuousSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  IsBoundedSMul.continuousSMul

private theorem coordinateUnitBlocks_of_derivativeJets {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : List (Fin 3) → (Fin 3 → ℝ) → V)
    (h : ∀ is p i, HasDerivAt (fun t : ℝ => J is (Function.update p i t)) (J (i::is) p) (p i))
    (is : List (Fin 3)) :
    Analysis.Calculus.coordinateBlocksPartial (is.map (fun i => (i,1))) (J []) = J is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,Analysis.Calculus.coordinateBlocksPartial]
    rw [ih]
    change Analysis.Calculus.coordinatePartial i (J is) = J (i::is)
    funext p
    exact (h is p i).deriv

theorem auxiliaryPhysicalFreeInverse_multiPartial (alpha : Fin 3 → ℕ) (n : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun q => Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he) p =
    auxiliaryPhysicalWeightJet (Analysis.WeightCalculus.multiIndexCoordinates alpha) n e
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he := by
  change Analysis.Calculus.coordinateMultiPartial alpha (auxiliaryPhysicalWeightJetChart n e he []) p = _
  rw [Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks]
  have h := coordinateUnitBlocks_of_derivativeJets (auxiliaryPhysicalWeightJetChart n e he)
    (fun is p i => auxiliaryPhysicalWeightJetChart_hasDerivAt_update is n e he p i)
    (Analysis.WeightCalculus.multiIndexCoordinates alpha)
  exact congrFun h p

theorem auxiliaryPhysicalFreeInverse_multiPartial_norm_le (alpha : Fin 3 → ℕ) (n : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fin 3 → ℝ) :
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun q => Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he) p‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, alpha i) := by
  rw [auxiliaryPhysicalFreeInverse_multiPartial]
  simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length] using!
    auxiliaryPhysicalWeightJet_norm_le (Analysis.WeightCalculus.multiIndexCoordinates alpha) n e
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he

theorem auxiliaryFixedEnergyWeightJet_zero_multiPartial (alpha : Fin 3 → ℕ) (n : ℕ)
    (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (p : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun q => auxiliaryFixedEnergyWeightJet [] n e p0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he) p =
    auxiliaryFixedEnergyWeightJet (Analysis.WeightCalculus.multiIndexCoordinates alpha) n e p0
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he := by
  change Analysis.Calculus.coordinateMultiPartial alpha (auxiliaryFixedEnergyWeightJetChart n e p0 he []) p = _
  rw [Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks]
  have h := coordinateUnitBlocks_of_derivativeJets (auxiliaryFixedEnergyWeightJetChart n e p0 he)
    (fun is p i => auxiliaryFixedEnergyWeightJetChart_hasDerivAt_update is n e p0 he p i)
    (Analysis.WeightCalculus.multiIndexCoordinates alpha)
  exact congrFun h p

theorem auxiliaryFixedEnergyWeightJet_zero_multiPartial_norm_le (alpha : Fin 3 → ℕ) (n : ℕ)
    (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) (p : Fin 3 → ℝ)
    (hp : ‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖ ≤ 1) :
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun q => auxiliaryFixedEnergyWeightJet [] n e p0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he) p‖ ≤
      2*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, alpha i) := by
  rw [auxiliaryFixedEnergyWeightJet_zero_multiPartial]
  simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length] using!
    auxiliaryFixedEnergyWeightJet_local_norm_le (Analysis.WeightCalculus.multiIndexCoordinates alpha) n e p0
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he hp

end WeakCoupling.Resolvent.Weights
