module

public import WeakCoupling.Resolvent.Weights.OperatorMultiIndex

/-!
# Uniform derivatives of the inverse free weight

The scalar and operator derivative formulas are collected into uniform bounds through order three for the inverse square-root free-energy weight.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance highNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance endNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance endRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance endRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance endRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

local instance energyNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Submodule.normedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he)
local instance energyMapNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance energyMapRealNormedSpace (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance energyMapRealBoundedSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.toIsBoundedSMul
local instance energyMapRealContinuousSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  IsBoundedSMul.continuousSMul

theorem weight_derivative_bounds (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (n : ℕ) (_hn : n ≤ 2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.physicalFreeInverse n e p he.2) ∧
    (∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∀ p : Fin 3 → ℝ,
      ‖Analysis.Calculus.coordinateMultiPartial alpha
        (fun q => Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2) p‖ ≤
        Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, alpha i)) ∧
    (∀ p0 : Fock.Momentum,
      ContDiff ℝ 3 (fun p : Fock.Momentum => auxiliaryFixedEnergyWeightJet [] n e p0 p he.2) ∧
      (∀ p : Fock.Momentum, (Resolvent.Auxiliary.energyEmbedding n e p0 he.2).comp
        (auxiliaryFixedEnergyWeightJet [] n e p0 p he.2) = Resolvent.Auxiliary.physicalFreeInverse n e p he.2) ∧
      (∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∀ p : Fin 3 → ℝ,
        ‖p0-(EuclideanSpace.equiv (Fin 3) ℝ).symm p‖ ≤ 1 →
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun q => auxiliaryFixedEnergyWeightJet [] n e p0 ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2) p‖ ≤
          2*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, alpha i))) := by
  refine ⟨auxiliaryPhysicalFreeInverse_contDiff n e he.2,?_,?_⟩
  · intro alpha _ p
    exact auxiliaryPhysicalFreeInverse_multiPartial_norm_le alpha n e he.2 p
  · intro p0
    refine ⟨auxiliaryFixedEnergyWeightJet_zero_contDiff n e p0 he.2,?_,?_⟩
    · intro p
      exact auxiliaryFixedEnergyWeightJet_zero_physical n e p0 p he.2
    · intro alpha _ p hp
      exact auxiliaryFixedEnergyWeightJet_zero_multiPartial_norm_le alpha n e p0 he.2 p hp

end WeakCoupling.Resolvent.Weights
