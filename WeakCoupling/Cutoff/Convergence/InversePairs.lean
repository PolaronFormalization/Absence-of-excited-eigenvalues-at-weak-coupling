module

public import WeakCoupling.Cutoff.Convergence.FormRepresentatives

/-!
# The common-space form and inverse pairs

The transported energy inverses are two-sided inverses of their common-space form
operators. The identities hold for both the cutoff construction and its singular limit.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Convergence

private theorem inverseCoordinateConjugation {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] E) (C : E →L[ℂ] H) (T Q : H →L[ℂ] H)
    (hCB : C.comp B=ContinuousLinearMap.id ℂ H) (hBC : B.comp C=ContinuousLinearMap.id ℂ E)
    (hQT : Q*T=1) (hTQ : T*Q=1) :
    (B.comp (Q.comp B.adjoint))*(C.adjoint.comp (T.comp C))=1 ∧
      (C.adjoint.comp (T.comp C))*(B.comp (Q.comp B.adjoint))=1 := by
  have ha : B.adjoint.comp C.adjoint=ContinuousLinearMap.id ℂ H := by
    have h := congrArg ContinuousLinearMap.adjoint hCB
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] using h
  have hb : C.adjoint.comp B.adjoint=ContinuousLinearMap.id ℂ E := by
    have h := congrArg ContinuousLinearMap.adjoint hBC
    simpa only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] using h
  constructor
  · apply ContinuousLinearMap.ext
    intro u
    change B (Q (B.adjoint (C.adjoint (T (C u)))))=u
    have hai := congrArg (fun L : H →L[ℂ] H => L (T (C u))) ha
    change B.adjoint (C.adjoint (T (C u)))=T (C u) at hai
    rw [hai]
    have hq := congrArg (fun L : H →L[ℂ] H => L (C u)) hQT
    change Q (T (C u))=C u at hq
    rw [hq]
    exact congrArg (fun L : E →L[ℂ] E => L u) hBC
  · apply ContinuousLinearMap.ext
    intro u
    change C.adjoint (T (C (B (Q (B.adjoint u)))))=u
    have hci := congrArg (fun L : H →L[ℂ] H => L (Q (B.adjoint u))) hCB
    change C (B (Q (B.adjoint u)))=Q (B.adjoint u) at hci
    rw [hci]
    have ht := congrArg (fun L : H →L[ℂ] H => L (B.adjoint u)) hTQ
    change T (Q (B.adjoint u))=B.adjoint u at ht
    rw [ht]
    exact congrArg (fun L : E →L[ℂ] E => L u) hb

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem formOperator_inverse_pair (Λ : Analysis.PositiveCutoff) :
    Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ*formOperator n e p0 p hn he g Λ=1 ∧
      formOperator n e p0 p hn he g Λ*Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ=1 := by
  simpa only [Cutoff.Inverse.referenceInverse,formOperator] using
    inverseCoordinateConjugation (Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) n)
      (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n) (Cutoff.Inverse.compressedEnergyOperator n e p hn he Λ g)
      (Cutoff.Inverse.energyInverse n e p hn he g hg hsmall Λ)
      (ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p) (-p0) n))
      (ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p0) (-p) n))
      (Cutoff.Inverse.compressedEnergyInverse_left n e p hn he Λ g hg hsmall)
      (Cutoff.Inverse.compressedEnergyInverse_right n e p hn he Λ g hg hsmall)

theorem singularFormOperator_inverse_pair :
    Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall*singularFormOperator n e p0 p hn he g=1 ∧
      singularFormOperator n e p0 p hn he g*Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall=1 := by
  simpa only [Cutoff.Inverse.singularReferenceInverse,singularFormOperator] using
    inverseCoordinateConjugation (Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) n)
      (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) n) (Resolvent.Auxiliary.compressedEnergyOperator n e p hn he g)
      (Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall)
      (ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p) (-p0) n))
      (ContinuousLinearMap.ext (Cutoff.Inverse.highEnergyCoordinateChange_cancel (-p0) (-p) n))
      (Resolvent.Auxiliary.compressedEnergyInverse_left n e p hn he g hg hsmall)
      (Resolvent.Auxiliary.compressedEnergyInverse_right n e p hn he g hg hsmall)

end WeakCoupling.Cutoff.Convergence
