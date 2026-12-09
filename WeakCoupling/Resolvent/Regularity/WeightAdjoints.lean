module

public import WeakCoupling.Analysis.RealOperators.Normed
public import WeakCoupling.Resolvent.Weights.PhysicalDerivative

/-!
# Self-adjoint derivatives of real weights

The reciprocal-weight derivative symbols are real. Their bounded multiplication operators are therefore self-adjoint, including the chart-dependent families.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance weightAdjointsHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance weightAdjointsEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance weightAdjointsEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance weightAdjointsEndBounded (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance weightAdjointsEndContinuous (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem physicalWeightJetChart_isSelfAdjoint (is : List (Fin 3)) (n : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fin 3 → ℝ) :
    (Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he is p).adjoint =
      Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he is p := by
  induction is generalizing p with
  | nil => exact Resolvent.Auxiliary.physicalFreeInverse_isSelfAdjoint n e _ he
  | cons i is ih =>
    have hd := Resolvent.Weights.auxiliaryPhysicalWeightJetChart_hasDerivAt_update is n e he p i
    have ha := (Analysis.RealOperators.boundedAdjointReal (H := Hamiltonian.HighSectorSpace n)).hasFDerivAt.comp_hasDerivAt (p i) hd
    have hEq : (fun t : ℝ => Analysis.RealOperators.boundedAdjointReal (Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he is (Function.update p i t))) =
        (fun t : ℝ => Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he is (Function.update p i t)) := by
      funext t
      exact ih _
    change HasDerivAt
      (fun t : ℝ => Analysis.RealOperators.boundedAdjointReal (Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he is (Function.update p i t)))
      (Analysis.RealOperators.boundedAdjointReal (Resolvent.Weights.auxiliaryPhysicalWeightJetChart n e he (i::is) p)) (p i) at ha
    rw [hEq] at ha
    exact ha.unique hd

theorem physicalWeightJet_isSelfAdjoint (is : List (Fin 3)) (n : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fock.Momentum) :
    (Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he).adjoint = Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he := by
  simpa only [Resolvent.Weights.auxiliaryPhysicalWeightJetChart,ContinuousLinearEquiv.symm_apply_apply] using!
    physicalWeightJetChart_isSelfAdjoint is n e he ((EuclideanSpace.equiv (Fin 3) ℝ) p)

end WeakCoupling.Resolvent.Regularity
