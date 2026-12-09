module

public import WeakCoupling.Resolvent.Auxiliary.PhysicalResolvent
public import WeakCoupling.Analysis.Forms.Resolvent
public import WeakCoupling.Hamiltonian.Compression

/-!
# A two-sided compressed resolvent

Transporting the normalized inverse through the energy-space equivalence gives a two-sided inverse of the shifted compressed form. Its physical realization is a resolvent of the compressed Hamiltonian, with the full operator domain included.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)

def compressedEnergyOperator (g : ℝ) : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  ((energyLiftEquivalence n e p hn he).symm.toContinuousLinearMap).adjoint.comp
    ((normalizedOperator g n e p he.2).comp
      (energyLiftEquivalence n e p hn he).symm.toContinuousLinearMap)

variable (g : ℝ) (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2)

def compressedEnergyInverse : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n :=
  (energyLiftEquivalence n e p hn he).toContinuousLinearMap.comp
    ((normalizedInverse g n e p he.2 hg hsmall).comp
      (energyLiftEquivalence n e p hn he).toContinuousLinearMap.adjoint)

theorem compressedEnergyOperator_spec (w u : Hamiltonian.HighEnergySpace (-p) n) :
    ⟪w,compressedEnergyOperator n e p hn he g u⟫_ℂ =
      (Hamiltonian.compressedForm g (-p) n none).form w u -
      ((e-1+(n : ℝ) : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n u⟫_ℂ := by
  let L := energyLiftEquivalence n e p hn he
  have hw : energyLift n e p he.2 (L.symm w) = (w : EnergySpace (-p)) := by
    rw [← energyLiftEquivalence_val n e p hn he]
    exact congrArg (fun z : Hamiltonian.HighEnergySpace (-p) n => (z : EnergySpace (-p))) (L.apply_symm_apply w)
  have hu : energyLift n e p he.2 (L.symm u) = (u : EnergySpace (-p)) := by
    rw [← energyLiftEquivalence_val n e p hn he]
    exact congrArg (fun z : Hamiltonian.HighEnergySpace (-p) n => (z : EnergySpace (-p))) (L.apply_symm_apply u)
  have hi : ⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n u⟫_ℂ =
      ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ := by
    change ⟪(Hamiltonian.highEnergyEmbedding (-p) n w : Fock.Space),
      (Hamiltonian.highEnergyEmbedding (-p) n u : Fock.Space)⟫_ℂ = _
    rw [Hamiltonian.highEnergyEmbedding_apply,Hamiltonian.highEnergyEmbedding_apply]
  calc
    _ = ⟪L.symm w,normalizedOperator g n e p he.2 (L.symm u)⟫_ℂ := by
      exact L.symm.toContinuousLinearMap.adjoint_inner_right w _
    _ = (Hamiltonian.form g (-p) none).form
        (energyLift n e p he.2 (L.symm w)) (energyLift n e p he.2 (L.symm u)) +
        ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (energyLift n e p he.2 (L.symm w)),
          Energy.embedding (-p) (energyLift n e p he.2 (L.symm u))⟫_ℂ :=
      normalizedOperator_form n e p hn he g (L.symm w) (L.symm u)
    _ = _ := by
      rw [hw,hu,hi]
      change (Hamiltonian.form g (-p) none).form w u + ((1-(n : ℝ)-e : ℝ) : ℂ)*
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ =
        (Hamiltonian.form g (-p) none).form w u - ((e-1+(n : ℝ) : ℝ) : ℂ)*
          ⟪Energy.embedding (-p) (w : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ
      push_cast
      ring

theorem compressedEnergyInverse_left :
    compressedEnergyInverse n e p hn he g hg hsmall * compressedEnergyOperator n e p hn he g = 1 := by
  let L := energyLiftEquivalence n e p hn he
  have ha (v : Hamiltonian.HighSectorSpace n) : L.toContinuousLinearMap.adjoint
      (L.symm.toContinuousLinearMap.adjoint v) = v := by
    have h : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap = ContinuousLinearMap.id ℂ (Hamiltonian.HighSectorSpace n) :=
      ContinuousLinearMap.ext L.symm_apply_apply
    have h' := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h'
    exact congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T v) h'
  apply ContinuousLinearMap.ext
  intro u
  change L (normalizedInverse g n e p he.2 hg hsmall
    (L.toContinuousLinearMap.adjoint (L.symm.toContinuousLinearMap.adjoint
      (normalizedOperator g n e p he.2 (L.symm u))))) = u
  rw [ha]
  have hm := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T (L.symm u))
    (normalizedInverse_left g n e p he.2 hg hsmall)
  change normalizedInverse g n e p he.2 hg hsmall
    (normalizedOperator g n e p he.2 (L.symm u)) = L.symm u at hm
  rw [hm,L.apply_symm_apply]

theorem compressedEnergyInverse_right :
    compressedEnergyOperator n e p hn he g * compressedEnergyInverse n e p hn he g hg hsmall = 1 := by
  let L := energyLiftEquivalence n e p hn he
  have ha (v : Hamiltonian.HighEnergySpace (-p) n) : L.symm.toContinuousLinearMap.adjoint
      (L.toContinuousLinearMap.adjoint v) = v := by
    have h : L.toContinuousLinearMap.comp L.symm.toContinuousLinearMap = ContinuousLinearMap.id ℂ (Hamiltonian.HighEnergySpace (-p) n) :=
      ContinuousLinearMap.ext L.apply_symm_apply
    have h' := congrArg ContinuousLinearMap.adjoint h
    simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at h'
    exact congrArg (fun T : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n => T v) h'
  apply ContinuousLinearMap.ext
  intro u
  change L.symm.toContinuousLinearMap.adjoint (normalizedOperator g n e p he.2
    (L.symm (L (normalizedInverse g n e p he.2 hg hsmall (L.toContinuousLinearMap.adjoint u))))) = u
  rw [L.symm_apply_apply]
  have hm := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T (L.toContinuousLinearMap.adjoint u))
    (normalizedInverse_right g n e p he.2 hg hsmall)
  change normalizedOperator g n e p he.2
    (normalizedInverse g n e p he.2 hg hsmall (L.toContinuousLinearMap.adjoint u)) = L.toContinuousLinearMap.adjoint u at hm
  rw [hm,ha]

theorem compressedEnergyInverse_physical :
    Analysis.Forms.physicalEnergyInverse (Hamiltonian.compressedForm g (-p) n none)
      (compressedEnergyInverse n e p hn he g hg hsmall) = resolvent n e p he g hg hsmall := by
  let L := energyLiftEquivalence n e p hn he
  have hj : (Hamiltonian.highEnergyEmbedding (-p) n).comp L.toContinuousLinearMap = physicalFreeInverse n e p he.2 :=
    ContinuousLinearMap.ext (energyLift_high_physical n e p hn he)
  have ha := congrArg ContinuousLinearMap.adjoint hj
  simp only [ContinuousLinearMap.adjoint_comp,physicalFreeInverse_isSelfAdjoint] at ha
  apply ContinuousLinearMap.ext
  intro f
  have hf := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T f) ha
  change L.toContinuousLinearMap.adjoint ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint f) =
    physicalFreeInverse n e p he.2 f at hf
  change Hamiltonian.highEnergyEmbedding (-p) n (L (normalizedInverse g n e p he.2 hg hsmall
    (L.toContinuousLinearMap.adjoint ((Hamiltonian.highEnergyEmbedding (-p) n).adjoint f)))) =
      physicalFreeInverse n e p he.2
        (normalizedInverse g n e p he.2 hg hsmall (physicalFreeInverse n e p he.2 f))
  rw [energyLift_high_physical n e p hn he,hf]

include hn in
theorem resolvent_isResolvent :
    LinearPMap.IsResolvent (Hamiltonian.compressed g (-p) n none) ((e-1+(n : ℝ) : ℝ) : ℂ)
      (resolvent n e p he g hg hsmall) := by
  have h := Analysis.Forms.physicalEnergyInverse_isResolvent (Hamiltonian.compressedForm g (-p) n none) (e-1+(n : ℝ))
    (compressedEnergyOperator n e p hn he g) (compressedEnergyInverse n e p hn he g hg hsmall)
    (compressedEnergyOperator_spec n e p hn he g)
    (compressedEnergyInverse_left n e p hn he g hg hsmall)
    (compressedEnergyInverse_right n e p hn he g hg hsmall)
  rw [compressedEnergyInverse_physical n e p hn he g hg hsmall] at h
  exact h

end WeakCoupling.Resolvent.Auxiliary
