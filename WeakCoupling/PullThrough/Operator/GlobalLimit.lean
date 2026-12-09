module

public import WeakCoupling.PullThrough.Operator.SourceFunctions
public import WeakCoupling.PullThrough.Operator.LocalLimit

/-!
# Global regular-source pull-through identities

A countable exhaustion of the annihilated momentum patches the local regular-source
identities into a global almost-everywhere statement. Total momentum remains fixed
throughout the exhaustion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1))

theorem singular_global :
    ∀ᵐ k ∂volume,
      Fock.annihilationField (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩) k =
        responseFunction m e p he g hg hs F hF k := by
  let A := Fock.annihilationField
    (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)
  have hball (N : ℕ) : ∀ᵐ k ∂volume,
      k ∈ Metric.closedBall (0 : Fock.Momentum) (N : ℝ) → A k = responseFunction m e p he g hg hs F hF k := by
    let K := Metric.closedBall (0 : Fock.Momentum) (N : ℝ)
    have hK : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hR : ∀ k ∈ K, ‖k‖ ≤ (N : ℝ) := by
      intro k hk
      simpa only [K,Metric.mem_closedBall,dist_zero_right] using hk
    have hlocal := singular_local m e p hm he g hg hs K hK N (Nat.cast_nonneg N) hR F hF
    have hrow := localInverseField_response_ae m e p he g hg hs F hF hm K hK
      (isBounded_of_norm_le K N hR) N hR
    have hleft := LpToLpRestrictCLM_coeFn ℂ K A
    have hEq : ∀ᵐ k ∂volume.restrict K, A k = responseFunction m e p he g hg hs F hF k := by
      filter_upwards [hleft,hrow] with k hl hr
      rw [hlocal] at hl
      exact hl.symm.trans hr
    exact (ae_restrict_iff' hK).mp hEq
  filter_upwards [ae_all_iff.mpr hball] with k hk
  obtain ⟨N,hN⟩ := exists_nat_ge ‖k‖
  apply hk N
  simpa only [Metric.mem_closedBall,dist_zero_right] using hN

theorem singular_global_source_domain :
    ∀ᵐ k ∂volume, ∃ q : Hamiltonian.HighSectorSpace m,
      (q : Fock.Space) = Fock.annihilationField F k - (Froehlich.Signed.formFactor g k : ℂ) •
        (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) ∧
      Fock.annihilationField (numberVector (m+1) e p hm he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩) k =
        (Resolvent.Auxiliary.resolvent m e (p+k) he g hg hs q : Fock.Space) := by
  filter_upwards [singular_global m e p hm he g hg hs F hF,
    sourceFunction_physical_ae m e p he g hg hs F hF] with k hpt hrow
  exact ⟨sourceFunction m e p he g hg hs F hF k,hrow,hpt⟩

end WeakCoupling.PullThrough.Operator
