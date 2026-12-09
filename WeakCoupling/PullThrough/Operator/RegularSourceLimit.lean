module

public import WeakCoupling.PullThrough.Operator.InverseFieldVarying
public import WeakCoupling.PullThrough.Operator.SourceField

/-!
# Local limits with the singular coefficient

On each bounded momentum set, the singular coefficient agrees with a sufficiently large
cutoff coefficient and belongs to local L². This identifies the limiting regular-source
terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

theorem localCutoffFormFactor_ae (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ)
    (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (hΛ : R ≤ Λ.val) :
    Interaction.cutoffFormFactorL2 g Λ.val Λ.property =ᵐ[volume.restrict K]
      (fun k => (Froehlich.Signed.formFactor g k : ℂ)) := by
  filter_upwards [ae_restrict_of_ae (s := K) (Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property),
    self_mem_ae_restrict hK] with k hk hmem
  rw [hk]
  simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_left ((hKR k hmem).trans hΛ)]

theorem regularSource_local_formFactor_memLp (g : ℝ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    MemLp (fun k => (Froehlich.Signed.formFactor g k : ℂ)) 2 (volume.restrict K) := by
  let L : Analysis.PositiveCutoff := ⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  exact MemLp.ae_eq (localCutoffFormFactor_ae g L K hK R hKR (le_max_left _ _))
    ((Lp.memLp (Interaction.cutoffFormFactorL2 g L.val L.property)).restrict K)

private theorem localPullthroughSource_continuous (m : ℕ) (K : Set Fock.Momentum)
    (F : Fock.NumberFormSpace) (v : Fock.Momentum → ℂ) (hv : MemLp v 2 (volume.restrict K)) :
    Continuous (fun u : Hamiltonian.HighSectorSpace m => localSource m K F u v hv) := by
  let B : Hamiltonian.HighSectorSpace m →L[ℂ] ℂ →L[ℂ] Hamiltonian.HighSectorSpace m :=
    ContinuousLinearMap.smulRightL ℂ ℂ (Hamiltonian.HighSectorSpace m) (ContinuousLinearMap.id ℂ ℂ)
  let A : Hamiltonian.HighSectorSpace m →L[ℂ] Lp (Hamiltonian.HighSectorSpace m) 2 (volume.restrict K) :=
    (B.compLpL₂ 2 (volume.restrict K)).flip (hv.toLp v)
  change Continuous (fun u : Hamiltonian.HighSectorSpace m => restrictedHighAnnihilationField m K F-A u)
  exact continuous_const.sub A.continuous

theorem regularSource_cutoff_vector_tendsto (m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hm : m+1 ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (F : Hamiltonian.HighSectorSpace (m+1)) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => Hamiltonian.highSectorProject m
      (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs F : Fock.Space)) atTop
      (𝓝 (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs F : Fock.Space))) := by
  have hR : Tendsto
      (fun Λ : Analysis.PositiveCutoff => Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs) atTop
      (𝓝 (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs)) :=
    (Cutoff.Convergence.resolvent_uniform_on_bounded (m+1) e 0 hm he g hg hs
      {p} Bornology.isBounded_singleton).tendsto_at (Set.mem_singleton p)
  let J : Hamiltonian.HighSectorSpace (m+1) →L[ℂ] Hamiltonian.HighSectorSpace m :=
    (Hamiltonian.highSectorProject m).comp (Hamiltonian.HighSectorSpace (m+1)).subtypeL
  let E : (Hamiltonian.HighSectorSpace (m+1) →L[ℂ] Hamiltonian.HighSectorSpace (m+1)) →L[ℂ] Hamiltonian.HighSectorSpace (m+1) :=
    ContinuousLinearMap.apply ℂ (Hamiltonian.HighSectorSpace (m+1)) F
  let A : (Hamiltonian.HighSectorSpace (m+1) →L[ℂ] Hamiltonian.HighSectorSpace (m+1)) →L[ℂ] Hamiltonian.HighSectorSpace m := J.comp E
  have hA : Tendsto
      (fun Λ : Analysis.PositiveCutoff => A (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs)) atTop
      (𝓝 (A (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs))) :=
    (A.continuous.tendsto (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs)).comp hR
  exact hA

theorem regularSource_local_source_tendsto (m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hm : m+1 ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => localSource m K F
      (Hamiltonian.highSectorProject m (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
      (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
      ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K)) atTop
      (𝓝 (localSource m K F
        (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
        (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR))) := by
  let hv := regularSource_local_formFactor_memLp g K hK R hKR
  have hbase := (localPullthroughSource_continuous m K F (fun k => (Froehlich.Signed.formFactor g k : ℂ)) hv).tendsto _
    |>.comp (regularSource_cutoff_vector_tendsto m e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)
  apply hbase.congr'
  have hevent : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, R ≤ Λ.val := by
    exact eventually_atTop.mpr ⟨⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩,
      fun Λ hΛ => (le_max_left R 1).trans hΛ⟩
  filter_upwards [hevent] with Λ hΛ
  unfold localSource
  rw [MemLp.toLp_congr _ hv (localCutoffFormFactor_ae g Λ K hK R hKR hΛ)]
  rfl

theorem regularSource_cutoff_rhs_tendsto (m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hm : m+1 ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => localCutoffInverseField m e p
      ((Nat.le_succ m).trans hm) he g hg hs K hK Λ
      (localSource m K F
        (Hamiltonian.highSectorProject m (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
        (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
        ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K))) atTop
      (𝓝 (localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK hKb
        (localSource m K F
          (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
          (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR)))) := by
  apply localCutoffInverseField_tendsto_varying
  exact regularSource_local_source_tendsto m e p hm he g hg hs K hK R hKR F hF

end WeakCoupling.PullThrough.Operator
