module

public import WeakCoupling.PullThrough.Operator.CutoffIdentity

/-!
# Global cutoff pull-through identities

A countable exhaustion of the annihilated momentum produces a global almost-everywhere
cutoff identity. For each fixed total momentum and cutoff, a single null set supports
all subsequent tests.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Lambda : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (F : Fock.NumberFormSpace) (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1))

def cutoffSourceFunction (k : Fock.Momentum) : Hamiltonian.HighSectorSpace m :=
  Hamiltonian.highSectorProject m (Fock.annihilationField F k) - (Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ) •
    cutoffVector m e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩

def cutoffResponseFunction (k : Fock.Momentum) : Fock.Space :=
  (Cutoff.Inverse.resolvent m e (p+k) he Lambda g hg hs
    (cutoffSourceFunction m e p he Lambda g hg hs F hF k) : Fock.Space)

theorem cutoffSourceFunction_physical_ae :
    ∀ᵐ k ∂volume, (cutoffSourceFunction m e p he Lambda g hg hs F hF k : Fock.Space)=
      Fock.annihilationField F k-(Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ) •
        (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) := by
  filter_upwards [annihilationField_mem_high_of_number_high m F hF] with k hk
  change Fock.highSectorProjection m (Fock.annihilationField F k)-(Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ) •
    (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space)=_
  rw [(Hamiltonian.highSector_mem_iff m _).mp hk]

include hm in
theorem localCutoffInverseField_response_ae (K : Set Fock.Momentum) (hK : MeasurableSet K) :
    (Hamiltonian.HighSectorSpace m).subtypeL.compLp
      (localCutoffInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK Lambda
        (cutoffSource m e p he Lambda g hg hs K F hF)) =ᵐ[volume.restrict K]
      cutoffResponseFunction m e p he Lambda g hg hs F hF := by
  let U := cutoffVector m e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩
  let S := cutoffSource m e p he Lambda g hg hs K F hF
  have hinput : S =ᵐ[volume.restrict K] cutoffSourceFunction m e p he Lambda g hg hs F hF := by
    have hphysical := localSource_physical m K F hF U
      (fun k => Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)
      ((Lp.memLp (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property)).restrict K)
    filter_upwards [hphysical,
      ae_restrict_of_ae (s := K) (Interaction.cutoffFormFactorL2_ae g Lambda.val Lambda.property),
      ae_restrict_of_ae (s := K) (cutoffSourceFunction_physical_ae m e p he Lambda g hg hs F hF)]
      with k hsource hcut hrow
    apply Subtype.ext
    change (S k : Fock.Space)=Fock.annihilationField F k-Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k •
      (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) at hsource
    rw [hcut] at hsource
    exact hsource.trans hrow.symm
  let A := localCutoffInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK Lambda S
  filter_upwards [(Hamiltonian.HighSectorSpace m).subtypeL.coeFn_compLp A,
    localCutoffInverseField_ae m e p ((Nat.le_succ m).trans hm) he g hg hs K hK Lambda S,hinput]
    with k hi ha hsrow
  change (Hamiltonian.HighSectorSpace m).subtypeL.compLp A k=_
  rw [hi,ha,hsrow]
  rfl

include hm in
theorem cutoff_global :
    ∀ᵐ k ∂volume,
      Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
        (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)) k=
      cutoffResponseFunction m e p he Lambda g hg hs F hF k := by
  let A := Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
    (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩))
  have hball (N : ℕ) : ∀ᵐ k ∂volume, k ∈ Metric.closedBall (0 : Fock.Momentum) (N : ℝ) →
      A k=cutoffResponseFunction m e p he Lambda g hg hs F hF k := by
    let K := Metric.closedBall (0 : Fock.Momentum) (N : ℝ)
    have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hR : ∀ k ∈ K, ‖k‖ ≤ (N : ℝ) := by
      intro k hk
      simpa only [K,Metric.mem_closedBall,dist_zero_right] using hk
    have hlocal := cutoff_local m e p hm he Lambda g hg hs K hK N (Nat.cast_nonneg N) hR F hF
    have hrow := localCutoffInverseField_response_ae m e p hm he Lambda g hg hs F hF K hK
    have hleft := LpToLpRestrictCLM_coeFn ℂ K A
    have hEq : ∀ᵐ k ∂volume.restrict K, A k=cutoffResponseFunction m e p he Lambda g hg hs F hF k := by
      filter_upwards [hleft,hrow] with k hl hr
      rw [hlocal] at hl
      exact hl.symm.trans hr
    exact (ae_restrict_iff' hK).mp hEq
  filter_upwards [ae_all_iff.mpr hball] with k hk
  obtain ⟨N,hN⟩ := exists_nat_ge ‖k‖
  apply hk N
  simpa only [Metric.mem_closedBall,dist_zero_right] using hN

include hm in
theorem cutoff_global_source_domain :
    ∀ᵐ k ∂volume, ∃ q : Hamiltonian.HighSectorSpace m,
      (q : Fock.Space)=Fock.annihilationField F k-(Froehlich.Signed.cutoffFormFactor g Lambda.val k : ℂ) •
        (Cutoff.Inverse.resolvent (m+1) e p he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
      Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
        (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Lambda g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)) k=
        (Cutoff.Inverse.resolvent m e (p+k) he Lambda g hg hs q : Fock.Space) := by
  filter_upwards [cutoff_global m e p hm he Lambda g hg hs F hF,
    cutoffSourceFunction_physical_ae m e p he Lambda g hg hs F hF] with k hpt hrow
  exact ⟨cutoffSourceFunction m e p he Lambda g hg hs F hF k,hrow,hpt⟩

end WeakCoupling.PullThrough.Operator
