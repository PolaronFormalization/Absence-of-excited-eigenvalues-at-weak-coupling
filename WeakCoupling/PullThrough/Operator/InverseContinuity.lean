module

public import WeakCoupling.PullThrough.Operator.FormContinuity
public import WeakCoupling.Cutoff.Convergence.InversePairs
public import WeakCoupling.Cutoff.Convergence.PhysicalResolvent
public import WeakCoupling.Analysis.Calculus.Inverse

/-!
# Continuity of the cutoff inverse

Both inverse identities identify the cutoff weak inverse with the inverse of the fixed
form operator. This yields continuity in operator norm as momentum varies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.PullThrough.Operator

theorem cutoffCommonEnergyInverse_continuous (n : ℕ) (e : ℝ) (p0 : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Λ : Analysis.PositiveCutoff) :
    Continuous (fun p : Fock.Momentum => Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hs Λ) := by
  let T := fun p : Fock.Momentum => Cutoff.Convergence.formOperator n e p0 p hn he g Λ
  let Q := fun p : Fock.Momentum => Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hs Λ
  have heq : Q = fun p => Ring.inverse (T p) := by
    funext p
    have hp := Cutoff.Convergence.formOperator_inverse_pair n e p0 p hn he g hg hs Λ
    exact (Analysis.Calculus.inverse_ringInverse (T p) (Q p) hp.2 hp.1).symm
  change Continuous Q
  rw [heq]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := Cutoff.Convergence.formOperator_inverse_pair n e p0 p hn he g hg hs Λ
  have hi : ContinuousAt
      (Ring.inverse : (Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n) →
        (Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n)) (T p) :=
    NormedRing.inverse_continuousAt (Analysis.Calculus.inverseUnit (T p) (Q p) hp.2 hp.1)
  have hT : ContinuousAt T p :=
    (cutoffCommonFormOperator_continuous n e p0 hn he g Λ).continuousAt
  exact hi.comp hT

theorem cutoffAuxiliaryResolvent_continuous (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Λ : Analysis.PositiveCutoff) :
    Continuous (fun p : Fock.Momentum => Cutoff.Inverse.resolvent n e p he Λ g hg hs) := by
  have h := (Cutoff.Convergence.physicalInverseMap (Hamiltonian.highEnergyEmbedding (-(0 : Fock.Momentum)) n)).continuous.comp
    (cutoffCommonEnergyInverse_continuous n e 0 hn he g hg hs Λ)
  simpa only [Function.comp_def,Cutoff.Convergence.referenceInverse_physical] using h

end WeakCoupling.PullThrough.Operator
