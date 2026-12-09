module

public import WeakCoupling.Resolvent.Regularity.InteractionSmooth
public import WeakCoupling.Resolvent.Weights.OperatorMultiIndex
public import WeakCoupling.Analysis.Calculus.BlockProduct

/-!
# Multi-index interaction derivatives

The Leibniz formula expresses each mixed derivative of the normalized interaction as a finite sum of differentiated weight pairings. Uniform bounds on these pairings give constants for all derivatives through order three.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped InnerProductSpace WeakCoupling.Analysis.BoundedEndReal
local instance interactionMultiHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance interactionMultiEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance interactionMultiEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance interactionMultiEndBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance interactionMultiEndContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

local instance interactionMultiEnergyNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  Submodule.normedAddCommGroup (Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he)
local instance interactionMultiMapNormedGroup (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance interactionMultiMapRealNormedSpace (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance interactionMultiMapBoundedSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  NormedSpace.toIsBoundedSMul
local instance interactionMultiMapContinuousSMul (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) :=
  IsBoundedSMul.continuousSMul

local instance interactionMultiNestedContinuous (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (he : e ≤ 0) :
    ContinuousSMul ℝ ((Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) →L[ℂ]
      (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)) := by
  exact Analysis.RealOperators.realContinuousSMulOfComplex
    (E := (Hamiltonian.HighSectorSpace n →L[ℂ] Resolvent.Auxiliary.AuxiliaryEnergySpace n e p0 he) →L[ℂ]
      (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n))

theorem interactionJetPair_fixed_sandwich (g : ℝ) (is js : List (Fin 3))
    (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    interactionJetPair g is js n e p he.2 =
      Analysis.Forms.formSandwichReal (fixedInteractionForm g n e p0 he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet is n e p0 p he.2)
        (Resolvent.Weights.auxiliaryFixedEnergyWeightJet js n e p0 p he.2) := by
  apply Analysis.Forms.formRepresentative_unique
  intro w u
  exact interactionJetPair_spec g is js n e p0 p hn he w u

theorem interactionOperator_multiPartial (alpha : Fin 3 → ℕ) (g : ℝ)
    (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (q : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => Resolvent.Auxiliary.interactionOperator g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q =
      ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
        interactionJetPair g (Analysis.WeightCalculus.multiIndexCoordinates beta)
          (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i)) n e
            ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2 := by
  let p0 : Fock.Momentum := 0
  let J := fun p : Fin 3 → ℝ => Resolvent.Weights.auxiliaryFixedEnergyWeightJet [] n e p0
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2
  let a := fixedInteractionForm g n e p0 he.2
  have hJ : ContDiff ℝ (∑ i, alpha i : ℕ) J := by
    exact Resolvent.Weights.auxiliaryFixedEnergyWeightJetChart_contDiff [] n e p0 he.2 (∑ i, alpha i)
  have hEq : (fun p => Resolvent.Auxiliary.interactionOperator g n e
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) =
      (fun p => Analysis.Forms.formSandwichReal a (J p) (J p)) := by
    funext p
    exact interaction_fixed_sandwich g n e p0 _ hn he
  rw [hEq]
  have h := Analysis.Calculus.coordinateMultiPartial_realBilinear alpha (Analysis.Forms.formSandwichReal a) J J
    Set.univ isOpen_univ hJ.contDiffOn hJ.contDiffOn q (Set.mem_univ q)
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro beta _
  apply congrArg (fun A => Analysis.Calculus.multiIndexBinomial alpha beta • A)
  dsimp only [J]
  rw [Resolvent.Weights.auxiliaryFixedEnergyWeightJet_zero_multiPartial,
    Resolvent.Weights.auxiliaryFixedEnergyWeightJet_zero_multiPartial]
  exact (interactionJetPair_fixed_sandwich g _ _ n e p0 _ hn he).symm

def interactionDerivativeBound (alpha : Fin 3 → ℕ) : ℝ :=
  ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i)*
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, (alpha i-beta i))*Resolvent.Auxiliary.resolventConstant)

theorem interactionDerivativeBound_nonneg (alpha : Fin 3 → ℕ) :
    0 ≤ interactionDerivativeBound alpha := by
  apply Finset.sum_nonneg
  intro beta _
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)) Resolvent.Auxiliary.resolventConstant_pos.le)

theorem interactionOperator_multiPartial_norm_le (alpha : Fin 3 → ℕ) (g : ℝ)
    (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (hg : |g| ≤ 1) (q : Fin 3 → ℝ) :
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => Resolvent.Auxiliary.interactionOperator g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q‖ ≤
      interactionDerivativeBound alpha*|g| := by
  classical
  rw [interactionOperator_multiPartial alpha g n e hn he]
  calc
    _ ≤ ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, ‖Analysis.Calculus.multiIndexBinomial alpha beta •
        interactionJetPair g (Analysis.WeightCalculus.multiIndexCoordinates beta)
          (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i)) n e
            ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2‖ := norm_sum_le _ _
    _ ≤ ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
        (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i)*
          Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, (alpha i-beta i))*Resolvent.Auxiliary.resolventConstant*|g|) := by
      apply Finset.sum_le_sum
      intro beta _
      have h := interactionJetPair_norm_le g (Analysis.WeightCalculus.multiIndexCoordinates beta)
        (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i)) n e
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2 hg
      have hN : ‖Analysis.Calculus.multiIndexBinomial alpha beta •
          interactionJetPair g (Analysis.WeightCalculus.multiIndexCoordinates beta)
            (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i)) n e
              ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2‖ ≤
          (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
            ‖interactionJetPair g (Analysis.WeightCalculus.multiIndexCoordinates beta)
              (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i)) n e
                ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2‖ := norm_nsmul_le
      have ht := hN.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length] using! ht
    _ = interactionDerivativeBound alpha*|g| := by
      simp only [interactionDerivativeBound,Finset.sum_mul,mul_assoc]

end WeakCoupling.Resolvent.Regularity
