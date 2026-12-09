module

public import WeakCoupling.PullThrough.Source.LocalIdentity
public import WeakCoupling.PullThrough.Operator.LocalLimit

/-!
# The form-source field identity

The pull-through field formula holds on every bounded momentum set. A countable
exhaustion gives one global almost-everywhere set for each fixed total momentum.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Source

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem numberVector_physical :
    Fock.numberFormEmbedding (numberVector e p he g hg hs) = Resolvent.Auxiliary.groundSourceVector e p he g hg hs :=
  Energy.numberCoordinates_intertwines (-p) _

theorem pullthrough_local_ae (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    ∀ᵐ k ∂volume.restrict K,
      Fock.annihilationField (numberVector e p he g hg hs) k =
        (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e (p+k) he g hg hs
          (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e p he g hg hs) := by
  let S := localField K (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
    (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR)
  let T := PullThrough.Operator.localSingularInverseField 0 e p (by norm_num) he g hg hs K hK hKb S
  have hleft := LpToLpRestrictCLM_coeFn ℂ K (Fock.annihilationField (numberVector e p he g hg hs))
  rw [pullthrough_local e p he g hg hs K hK hKb R hKR] at hleft
  filter_upwards [hleft,(Hamiltonian.HighSectorSpace 0).subtypeL.coeFn_compLp T,
    PullThrough.Operator.localSingularInverseField_ae 0 e p (by norm_num) he g hg hs K hK hKb S,
    localField_physical K (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
      (fun k => (Froehlich.Signed.formFactor g k : ℂ))
      (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR)] with k hl hj ht hsource
  change (S k : Fock.Space) = _ at hsource
  calc
    _ = ((Hamiltonian.HighSectorSpace 0).subtypeL.compLp T k : Fock.Space) := hl.symm
    _ = (Resolvent.Auxiliary.resolvent 0 e (p+k) he g hg hs (S k) : Fock.Space) := by rw [hj,ht]; rfl
    _ = Resolvent.Auxiliary.z e (p+k) he g hg hs (S k : Fock.Space) :=
      (Resolvent.Auxiliary.extendedResolvent_on_high 0 e (p+k) he g hg hs (S k)).symm
    _ = _ := by rw [hsource,map_smul]

theorem pullthrough_global :
    ∀ᵐ k ∂volume, Fock.annihilationField (numberVector e p he g hg hs) k =
      (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e (p+k) he g hg hs
        (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e p he g hg hs) := by
  have hball (N : ℕ) : ∀ᵐ k ∂volume,
      k ∈ Metric.closedBall (0 : Fock.Momentum) (N : ℝ) →
      Fock.annihilationField (numberVector e p he g hg hs) k =
        (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e (p+k) he g hg hs
          (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e p he g hg hs) := by
    let K := Metric.closedBall (0 : Fock.Momentum) (N : ℝ)
    have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hR : ∀ k ∈ K, ‖k‖ ≤ (N : ℝ) := by
      intro k hk
      simpa only [K,Metric.mem_closedBall,dist_zero_right] using hk
    exact (ae_restrict_iff' hK).mp
      (pullthrough_local_ae e p he g hg hs K hK
        (PullThrough.Operator.isBounded_of_norm_le K N hR) N hR)
  filter_upwards [ae_all_iff.mpr hball] with k hk
  obtain ⟨N,hN⟩ := exists_nat_ge ‖k‖
  apply hk N
  simpa only [Metric.mem_closedBall,dist_zero_right] using hN

end WeakCoupling.PullThrough.Source
