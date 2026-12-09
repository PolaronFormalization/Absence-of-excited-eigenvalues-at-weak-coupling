module

public import WeakCoupling.Resolvent.Regularity.InteractionSmooth
public import WeakCoupling.Analysis.Calculus.InverseFamily
public import WeakCoupling.Resolvent.Weights.PhysicalRegularity
public import WeakCoupling.Resolvent.Auxiliary.PhysicalResolvent

/-!
# Smoothness of the auxiliary inverse

The two-sided normalized inverse inherits real operator-norm smoothness from the normalized interaction. Multiplication by the free inverse weights gives smoothness of the physical resolvent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance inverseSmoothHighNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance inverseSmoothEndNormedGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance inverseSmoothEndRealNormedSpace (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance inverseSmoothEndRealBoundedSMul (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance inverseSmoothEndRealContinuousSMul (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem normalizedOperator_contDiff (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedOperator g n e p he.2) := by
  exact contDiff_const.add (interactionOperator_contDiff g n e hn he)

theorem normalizedInverse_contDiff (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  apply Analysis.Calculus.inverseFamily_contDiffAt
    (fun q => Resolvent.Auxiliary.normalizedOperator g n e q he.2)
    (fun q => Resolvent.Auxiliary.normalizedInverse g n e q he.2 hg hsmall) p 3
    (normalizedOperator_contDiff g n e hn he).contDiffAt
  exact Filter.Eventually.of_forall (fun q =>
    ⟨Resolvent.Auxiliary.normalizedInverse_right g n e q he.2 hg hsmall,
     Resolvent.Auxiliary.normalizedInverse_left g n e q he.2 hg hsmall⟩)

theorem resolvent_contDiff (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.resolvent n e p he g hg hsmall) := by
  let B := ContinuousLinearMap.mul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)
  have hG : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.physicalFreeInverse n e p he.2) := by
    simpa only [] using! Resolvent.Weights.auxiliaryPhysicalFreeInverse_contDiff n e he.2
  have hQ : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall) :=
    normalizedInverse_contDiff g n e hn he hg hsmall
  have hI : ContDiff ℝ 3 (fun p : Fock.Momentum => B
      (Resolvent.Auxiliary.normalizedInverse g n e p he.2 hg hsmall) (Resolvent.Auxiliary.physicalFreeInverse n e p he.2)) := by
    simpa only [Function.comp_apply] using! (B.contDiff.comp hQ).clm_apply hG
  have hO := (B.contDiff.comp hG).clm_apply hI
  simpa only [Function.comp_apply,B,ContinuousLinearMap.mul_apply',Resolvent.Auxiliary.resolvent] using! hO

end WeakCoupling.Resolvent.Regularity
