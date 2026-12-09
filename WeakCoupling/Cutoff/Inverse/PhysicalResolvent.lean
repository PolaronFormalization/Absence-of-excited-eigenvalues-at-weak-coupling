module

public import WeakCoupling.Cutoff.Inverse.EnergyInverse
public import WeakCoupling.Analysis.Forms.Resolvent

/-!
# The physical compressed cutoff resolvent

The cutoff energy inverse is identified with the inverse of the compressed form
operator. Composing with the physical embeddings gives a resolvent of the
compressed cutoff Hamiltonian, with its operator-norm bound.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

private theorem conjugatedInverse_left {H E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : H ≃L[ℂ] E) (M Q : H →L[ℂ] H) (hQM : Q*M=1) :
    (L.toContinuousLinearMap.comp (Q.comp L.toContinuousLinearMap.adjoint)) *
      (L.symm.toContinuousLinearMap.adjoint.comp (M.comp L.symm.toContinuousLinearMap)) = 1 := by
  have ha (v : H) : L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint v) = v := by
    have h : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.id ℂ H :=
      ContinuousLinearMap.ext L.symm_apply_apply
    have h' := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h'
    exact congrArg (fun T : H →L[ℂ] H => T v) h'
  apply ContinuousLinearMap.ext
  intro u
  change L (Q (L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint (M (L.symm u))))) = u
  rw [ha]
  have hm := congrArg (fun T : H →L[ℂ] H => T (L.symm u)) hQM
  change Q (M (L.symm u)) = L.symm u at hm
  rw [hm,L.apply_symm_apply]

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)

def compressedEnergyOperator (g : ℝ) : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  ((Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).symm.toContinuousLinearMap).adjoint.comp
    ((normalizedOperator g Λ.val Λ.property n e p he.2).comp
      (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he).symm.toContinuousLinearMap)

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def resolvent : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  (Resolvent.Auxiliary.physicalFreeInverse n e p he.2).comp
    ((normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall).comp
      (Resolvent.Auxiliary.physicalFreeInverse n e p he.2))

theorem compressedEnergyOperator_spec (w u : Hamiltonian.HighEnergySpace (-p) n) :
    ⟪w,compressedEnergyOperator n e p hn he Λ g u⟫_ℂ =
      (Hamiltonian.compressedForm g (-p) n (some Λ)).form w u -
      ((e-1+(n : ℝ) : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n u⟫_ℂ := by
  let L := Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
  have hw : Resolvent.Auxiliary.energyLift n e p he.2 (L.symm w) = (w : EnergySpace (-p)) := by
    rw [← Resolvent.Auxiliary.energyLiftEquivalence_val n e p hn he]
    exact congrArg (fun z : Hamiltonian.HighEnergySpace (-p) n => (z : EnergySpace (-p))) (L.apply_symm_apply w)
  have hu : Resolvent.Auxiliary.energyLift n e p he.2 (L.symm u) = (u : EnergySpace (-p)) := by
    rw [← Resolvent.Auxiliary.energyLiftEquivalence_val n e p hn he]
    exact congrArg (fun z : Hamiltonian.HighEnergySpace (-p) n => (z : EnergySpace (-p))) (L.apply_symm_apply u)
  have hi : ⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n u⟫_ℂ =
      ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ := by
    change ⟪(Hamiltonian.highEnergyEmbedding (-p) n w : Fock.Space),
      (Hamiltonian.highEnergyEmbedding (-p) n u : Fock.Space)⟫_ℂ = _
    rw [Hamiltonian.highEnergyEmbedding_apply,Hamiltonian.highEnergyEmbedding_apply]
  calc
    _ = ⟪L.symm w,normalizedOperator g Λ.val Λ.property n e p he.2 (L.symm u)⟫_ℂ := by
      exact L.symm.toContinuousLinearMap.adjoint_inner_right w _
    _ = (Hamiltonian.form g (-p) (some Λ)).form
        (Resolvent.Auxiliary.energyLift n e p he.2 (L.symm w)) (Resolvent.Auxiliary.energyLift n e p he.2 (L.symm u)) +
        ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (Resolvent.Auxiliary.energyLift n e p he.2 (L.symm w)),
          Energy.embedding (-p) (Resolvent.Auxiliary.energyLift n e p he.2 (L.symm u))⟫_ℂ :=
      normalizedOperator_form n e p hn he g Λ (L.symm w) (L.symm u)
    _ = _ := by
      rw [hw,hu,hi]
      change (Hamiltonian.form g (-p) (some Λ)).form w u + ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ =
        (Hamiltonian.form g (-p) (some Λ)).form w u - ((e-1+(n : ℝ) : ℝ) : ℂ)*
          ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ
      push_cast
      ring

theorem compressedEnergyInverse_left :
    energyInverse n e p hn he g hg hsmall Λ * compressedEnergyOperator n e p hn he Λ g = 1 := by
  simpa only [energyInverse,compressedEnergyOperator] using
    conjugatedInverse_left (Resolvent.Auxiliary.energyLiftEquivalence n e p hn he)
      (normalizedOperator g Λ.val Λ.property n e p he.2)
      (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall)
      (normalizedInverse_left g Λ.val Λ.property n e p he.2 hg hsmall)

theorem compressedEnergyInverse_right :
    compressedEnergyOperator n e p hn he Λ g * energyInverse n e p hn he g hg hsmall Λ = 1 := by
  let L := Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
  have ha (v : Hamiltonian.HighEnergySpace (-p) n) : L.symm.toContinuousLinearMap.adjoint
      (L.toContinuousLinearMap.adjoint v) = v := by
    have h : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap = ContinuousLinearMap.id ℂ (Hamiltonian.HighEnergySpace (-p) n) :=
      ContinuousLinearMap.ext L.apply_symm_apply
    have h' := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h'
    exact congrArg (fun T : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n => T v) h'
  apply ContinuousLinearMap.ext
  intro u
  change L.symm.toContinuousLinearMap.adjoint (normalizedOperator g Λ.val Λ.property n e p he.2
    (L.symm (L (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall (L.toContinuousLinearMap.adjoint u))))) = u
  rw [L.symm_apply_apply]
  have hm := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T (L.toContinuousLinearMap.adjoint u))
    (normalizedInverse_right g Λ.val Λ.property n e p he.2 hg hsmall)
  change normalizedOperator g Λ.val Λ.property n e p he.2
    (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall (L.toContinuousLinearMap.adjoint u)) = L.toContinuousLinearMap.adjoint u at hm
  rw [hm,ha]

theorem compressedEnergyInverse_physical :
    Analysis.Forms.physicalEnergyInverse (Hamiltonian.compressedForm g (-p) n (some Λ))
      (energyInverse n e p hn he g hg hsmall Λ) = resolvent n e p he Λ g hg hsmall := by
  let L := Resolvent.Auxiliary.energyLiftEquivalence n e p hn he
  have hj : (Hamiltonian.highEnergyEmbedding (-p) n).comp L.toContinuousLinearMap = Resolvent.Auxiliary.physicalFreeInverse n e p he.2 :=
    ContinuousLinearMap.ext (Resolvent.Auxiliary.energyLift_high_physical n e p hn he)
  have ha := congrArg ContinuousLinearMap.adjoint hj
  simp only [ContinuousLinearMap.adjoint_comp,Resolvent.Auxiliary.physicalFreeInverse_isSelfAdjoint] at ha
  apply ContinuousLinearMap.ext
  intro f
  have hf := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T f) ha
  change L.toContinuousLinearMap.adjoint ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint f) =
    Resolvent.Auxiliary.physicalFreeInverse n e p he.2 f at hf
  change Hamiltonian.highEnergyEmbedding (-p) n (L (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall
    (L.toContinuousLinearMap.adjoint ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint f)))) =
      Resolvent.Auxiliary.physicalFreeInverse n e p he.2
        (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall (Resolvent.Auxiliary.physicalFreeInverse n e p he.2 f))
  rw [Resolvent.Auxiliary.energyLift_high_physical n e p hn he,hf]

include hn in
theorem resolvent_isResolvent :
    LinearPMap.IsResolvent (Hamiltonian.compressed g (-p) n (some Λ)) ((e-1+(n : ℝ) : ℝ) : ℂ)
      (resolvent n e p he Λ g hg hsmall) := by
  have h := Analysis.Forms.physicalEnergyInverse_isResolvent (Hamiltonian.compressedForm g (-p) n (some Λ)) (e-1+(n : ℝ))
    (compressedEnergyOperator n e p hn he Λ g) (energyInverse n e p hn he g hg hsmall Λ)
    (compressedEnergyOperator_spec n e p hn he Λ g)
    (compressedEnergyInverse_left n e p hn he Λ g hg hsmall)
    (compressedEnergyInverse_right n e p hn he Λ g hg hsmall)
  rw [compressedEnergyInverse_physical n e p hn he Λ g hg hsmall] at h
  exact h

theorem resolvent_norm_le : ‖resolvent n e p he Λ g hg hsmall‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have hG (u : Hamiltonian.HighSectorSpace n) : ‖Resolvent.Auxiliary.physicalFreeInverse n e p he.2 u‖ ≤ ‖u‖ :=
    ((Resolvent.Auxiliary.physicalFreeInverse n e p he.2).le_opNorm u).trans
      (by nlinarith [Resolvent.Auxiliary.physicalFreeInverse_norm_le n e p he.2,norm_nonneg u])
  have hM := (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall).le_opNorm
    (Resolvent.Auxiliary.physicalFreeInverse n e p he.2 f)
  have hMi := normalizedInverse_norm_le g Λ.val Λ.property n e p he.2 hg hsmall
  change ‖Resolvent.Auxiliary.physicalFreeInverse n e p he.2
    (normalizedInverse g Λ.val Λ.property n e p he.2 hg hsmall (Resolvent.Auxiliary.physicalFreeInverse n e p he.2 f))‖ ≤ 2*‖f‖
  exact (hG _).trans (hM.trans (by nlinarith [hG f,norm_nonneg (Resolvent.Auxiliary.physicalFreeInverse n e p he.2 f)]))

end WeakCoupling.Cutoff.Inverse
