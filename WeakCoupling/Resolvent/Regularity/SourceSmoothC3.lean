module

public import WeakCoupling.Resolvent.Regularity.SourceSmoothContinuity
public import WeakCoupling.Resolvent.Regularity.SourceJetsIdentification
public import WeakCoupling.Analysis.WeightCalculus.CoordinateJets

/-!
# Three derivatives of the normalized source

The L² source derivatives and their continuous coordinate derivatives give three continuous total derivatives. The one-particle inclusion transfers this regularity to the high-sector normalized source.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

theorem sourceJetChartL2_contDiff (is : List (Fin 3)) (g e : ℝ) (he : e ≤ 0) (k : ℕ) :
    ContDiff ℝ k (fun q : Fin 3 → ℝ => sourceJetChartL2 is g e q he) := by
  apply contDiffOn_univ.mp
  apply Analysis.WeightCalculus.contDiffOn_of_continuousCoordinateJets
    (fun js q => sourceJetChartL2 js g e q he) (is.length+k) Set.univ isOpen_univ
  · intro js _
    exact (sourceJetChartL2_continuous js g e he).continuousOn
  · intro js _ q _ i
    exact sourceJetChartL2_hasDerivAt_update js g e he q i
  · exact le_rfl

theorem sourceJetL2_contDiff (is : List (Fin 3)) (g e : ℝ) (he : e ≤ 0) (k : ℕ) :
    ContDiff ℝ k (fun p : Fock.Momentum => sourceJetL2 is g e p he) := by
  have h := (sourceJetChartL2_contDiff is g e he k).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).contDiff
  simpa only [Function.comp_def,sourceJetChartL2,ContinuousLinearEquiv.symm_apply_apply] using! h

def oneParticleHighInclusion : Fock.OneParticleSpace →L[ℂ] Hamiltonian.HighSectorSpace 1 :=
  Fock.oneParticleInclusion.codRestrict (Hamiltonian.HighSectorSpace 1) (by
    intro f
    apply (Hamiltonian.highSector_mem_iff 1 _).mpr
    apply lp.ext
    funext m
    rw [Fock.highSectorProjection_apply]
    by_cases hm : 1 ≤ m
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm,Fock.oneParticleInclusion_apply,
        lp.single_apply_ne 2 1 (Fock.oneParticleCoordinate f) (by omega : m ≠ 1)])

theorem sourceJetHigh_inclusion (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    oneParticleHighInclusion (sourceJetL2 is g e p he) = sourceJetHigh is g e p he := rfl

local instance sourceSmoothC3HighNormedGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceSmoothC3HighRealSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _

theorem sourceJetHigh_contDiff (is : List (Fin 3)) (g e : ℝ) (he : e ≤ 0) (k : ℕ) :
    ContDiff ℝ k (fun p : Fock.Momentum => sourceJetHigh is g e p he) := by
  have h := (oneParticleHighInclusion.restrictScalars ℝ).contDiff.comp
    (sourceJetL2_contDiff is g e he k)
  have heq : (fun p : Fock.Momentum => oneParticleHighInclusion (sourceJetL2 is g e p he)) =
      (fun p => sourceJetHigh is g e p he) := by
    funext p
    exact sourceJetHigh_inclusion is g e p he
  change ContDiff ℝ k (fun p : Fock.Momentum => oneParticleHighInclusion (sourceJetL2 is g e p he)) at h
  rw [heq] at h
  exact h

theorem normalizedSource_contDiff (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => normalizedSource g e p he.2) := by
  have heq : (fun p : Fock.Momentum => normalizedSource g e p he.2) =
      (fun p => sourceJetHigh [] g e p he.2) := by
    funext p
    exact normalizedSource_eq_sourceJetHigh g e p he
  rw [heq]
  exact sourceJetHigh_contDiff [] g e he.2 3

end WeakCoupling.Resolvent.Regularity
