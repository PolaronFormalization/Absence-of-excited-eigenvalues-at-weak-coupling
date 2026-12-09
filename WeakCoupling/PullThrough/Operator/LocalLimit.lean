module

public import WeakCoupling.PullThrough.Operator.NumberConvergence
public import WeakCoupling.PullThrough.Operator.RegularSourceLimit
public import WeakCoupling.PullThrough.Operator.CutoffIdentity

/-!
# Combining the local cutoff limits

The left and right sides of the regular-source pull-through identity converge in the
same local L² space. Equality of the cutoff expressions therefore identifies their
limits.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

theorem isBounded_of_norm_le (K : Set Fock.Momentum) (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    Bornology.IsBounded K := isBounded_iff_forall_norm_le.mpr ⟨R,hKR⟩

theorem cutoffVector_eq_project (m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Lambda : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (F : Hamiltonian.HighSectorSpace (m+1)) :
    cutoffVector m e p he Lambda g hg hs F=
      Hamiltonian.highSectorProject m (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs F : Fock.Space) := by
  apply Subtype.ext
  change (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs F : Fock.Space)=
    Fock.highSectorProjection m (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs F : Fock.Space)
  exact ((Hamiltonian.highSector_mem_iff m _).mp (Fock.Commutators.highSector_mem_of_succ m _
    (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs F).property)).symm

theorem cutoffSource_eq_regular (m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Lambda : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (K : Set Fock.Momentum) (F : Fock.NumberFormSpace) (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    cutoffSource m e p he Lambda g hg hs K F hF=
      localSource m K F
        (Hamiltonian.highSectorProject m (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
        (fun k => Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)
        ((Lp.memLp (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property)).restrict K) := by
  unfold cutoffSource
  rw [cutoffVector_eq_project]

theorem singular_local (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
      (Fock.annihilationField (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩))=
      (Hamiltonian.HighSectorSpace m).subtypeL.compLp
        (localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK
          (isBounded_of_norm_le K R hKR)
          (localSource m K F
            (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
            (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR))) := by
  let f : Hamiltonian.HighSectorSpace (m+1) := ⟨Fock.numberFormEmbedding F,hF⟩
  let J : Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K) →L[ℂ]
      Lp Fock.Space 2 ((volume : Measure Fock.Momentum).restrict K) :=
    (Hamiltonian.HighSectorSpace m).subtypeL.compLpL 2 ((volume : Measure Fock.Momentum).restrict K)
  let Q : Analysis.PositiveCutoff → Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K) := fun Lambda =>
    localCutoffInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK Lambda
      (localSource m K F
        (Hamiltonian.highSectorProject m (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs f : Fock.Space))
        (fun k => Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)
        ((Lp.memLp (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property)).restrict K))
  let S := localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK
    (isBounded_of_norm_le K R hKR)
    (localSource m K F
      (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs f : Fock.Space))
      (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR))
  have hQ : Tendsto Q atTop (𝓝 S) :=
    regularSource_cutoff_rhs_tendsto m e p hm he g hg hs K hK (isBounded_of_norm_le K R hKR) R hKR F hF
  have hright : Tendsto (fun Lambda => J (Q Lambda)) atTop (𝓝 (J S)) := (J.continuous.tendsto S).comp hQ
  have hleft := regularCutoff_annihilation_local_tendsto (m+1) e p hm he g hg hs f K
  have hcut (Lambda : Analysis.PositiveCutoff) :
      LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
          (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Lambda g hg hs f)))=J (Q Lambda) := by
    have h := cutoff_local m e p hm he Lambda g hg hs K hK R hR hKR F hF
    rw [cutoffSource_eq_regular] at h
    exact h
  have heq : (fun Lambda : Analysis.PositiveCutoff =>
      LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
          (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Lambda g hg hs f))))=(fun Lambda => J (Q Lambda)) := funext hcut
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end WeakCoupling.PullThrough.Operator
