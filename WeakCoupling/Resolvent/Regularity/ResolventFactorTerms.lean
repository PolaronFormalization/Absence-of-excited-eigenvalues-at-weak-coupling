module

public import WeakCoupling.Resolvent.Regularity.WeightAdjoints
public import WeakCoupling.Resolvent.Regularity.RelativeJets

/-!
# Factoring individual resolvent terms

Self-adjoint weight derivatives give both left and right factorizations by the free inverse. These identities isolate the bounded middle factor in each differentiated resolvent term.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

theorem physicalWeightJet_right_factor (is : List (Fin 3)) (n : ℕ)
    (e : ℝ) (he : e ≤ 0) (p : Fock.Momentum) :
    Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he =
      (relativeWeightJet is n e p he).adjoint.comp (Resolvent.Auxiliary.physicalFreeInverse n e p he) := by
  have h := congrArg ContinuousLinearMap.adjoint (relativeWeightJet_factor is n e p he)
  rw [ContinuousLinearMap.adjoint_comp,Resolvent.Auxiliary.physicalFreeInverse_isSelfAdjoint,
    physicalWeightJet_isSelfAdjoint] at h
  exact h.symm

def resolventMiddleTerm (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :
    Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (relativeWeightJet is n e p he).comp
    (A.comp (relativeWeightJet js n e p he).adjoint)

theorem resolventMiddleTerm_factor (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :
    (Resolvent.Weights.auxiliaryPhysicalWeightJet is n e p he).comp
      (A.comp (Resolvent.Weights.auxiliaryPhysicalWeightJet js n e p he)) =
    (Resolvent.Auxiliary.physicalFreeInverse n e p he).comp
      ((resolventMiddleTerm is js n e p he A).comp (Resolvent.Auxiliary.physicalFreeInverse n e p he)) := by
  rw [←relativeWeightJet_factor is n e p he,
    physicalWeightJet_right_factor js n e he p]
  simp only [resolventMiddleTerm,ContinuousLinearMap.comp_assoc]

end WeakCoupling.Resolvent.Regularity
