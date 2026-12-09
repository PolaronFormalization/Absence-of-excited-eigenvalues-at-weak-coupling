module

public import WeakCoupling.Analysis.Forms.PullbackReal
public import WeakCoupling.Analysis.RealOperators.ScalarAction
public import WeakCoupling.Resolvent.Regularity.InteractionJets
public import WeakCoupling.Resolvent.Weights.FixedEnergyRegularity

/-!
# Smoothness of the normalized interaction

A fixed-domain form representation expresses the normalized interaction as a smooth pair of weight operators around a bounded form. It is therefore smooth in the real operator norm.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped InnerProductSpace WeakCoupling.Analysis.BoundedEndReal
local instance interactionSmoothHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance interactionSmoothEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance interactionSmoothEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance interactionSmoothEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance interactionSmoothEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

local instance interactionSmoothEnergyNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Submodule.normedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he)
local instance interactionSmoothMapNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance interactionSmoothMapRealNormedSpace (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance interactionSmoothMapBoundedSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.toIsBoundedSMul
local instance interactionSmoothMapContinuousSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  IsBoundedSMul.continuousSMul

local instance interactionSmoothNestedContinuous (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ ((Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) →L[ℂ]
      (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)) := by
  exact Analysis.RealOperators.realContinuousSMulOfComplex
    (E := (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) →L[ℂ]
      (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n))

def fixedInteractionForm (g : ℝ) (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    MathPhys.BoundedForm (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Analysis.Forms.boundedFormPullback (Interaction.form g (-p0))
    (Resolvent.Auxiliary.toEnergy n e p0 he) (Resolvent.Auxiliary.toEnergy n e p0 he)

theorem interaction_fixed_sandwich (g : ℝ) (n : ℕ) (e : ℝ)
    (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    Resolvent.Auxiliary.interactionOperator g n e p he.2 =
      Analysis.Forms.formSandwichReal (fixedInteractionForm g n e p0 he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2) := by
  apply Analysis.Forms.formRepresentative_unique
  intro w u
  change Interaction.form g (-p0)
    (originalWeightJet [] n e p0 p he.2 w)
    (originalWeightJet [] n e p0 p he.2 u) = _
  have h := interactionJetPair_spec g [] [] n e p0 p hn he w u
  simpa only [interactionJetPair,relativeWeightJet_nil,
    ContinuousLinearMap.adjoint_one,ContinuousLinearMap.comp_apply,one_apply_eq_self] using h

theorem interactionOperator_contDiff (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.interactionOperator g n e p he.2) := by
  let p0 : Fock.Momentum := 0
  have hf := Resolvent.Weights.auxiliaryFixedEnergyWeightJet_zero_contDiff n e p0 he.2
  have h := Analysis.Forms.formSandwichReal_contDiff
    (fixedInteractionForm g n e p0 he.2) 3
    (fun p : Fock.Momentum => Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2)
    (fun p : Fock.Momentum => Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2) hf hf
  have hEq : (fun p : Fock.Momentum => Resolvent.Auxiliary.interactionOperator g n e p he.2) =
      (fun p => Analysis.Forms.formSandwichReal (fixedInteractionForm g n e p0 he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0 p he.2)) := by
    funext p
    exact interaction_fixed_sandwich g n e p0 p hn he
  rw [hEq]
  exact h

end WeakCoupling.Resolvent.Regularity
