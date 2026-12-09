module

public import WeakCoupling.Fock.Core.Fields
public import WeakCoupling.Fock.AnnihilationField

/-!
# Annihilation sections of core vectors

Annihilation lowers the particle support of a finite-sector vector almost everywhere.
For a bounded-momentum core vector, its sections remain in the bounded-momentum core on
one common set of full measure.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Fock.Commutators

theorem annihilationField_finite_bound_ae (x : Fock.NumberFormSpace) (M : ℕ)
    (hx : ∀ n, M < n → Fock.numberFormEmbedding x n = 0) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n, M < n → (Fock.annihilationField x k) n = 0 := by
  have hz (n : ℕ) : ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      M < n → Fock.Currying.curry n (Fock.numberFormEmbedding x (n+1)) k = 0 := by
    by_cases hn : M < n
    · have hu := hx (n+1) (by omega)
      rw [hu, map_zero]
      filter_upwards [Lp.coeFn_zero (E := Fock.Sector n) (p := 2)
        (μ := (volume : Measure Fock.Momentum))] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk
    · exact Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [Fock.annihilationField_scaled_common_ae x, ae_all_iff.mpr hz] with k hk hz
  intro n hn
  rw [hk n, hz n hn, smul_zero]

theorem annihilationField_finiteSectorDomain_ae (x : Fock.NumberFormSpace) (M : ℕ)
    (hx : ∀ n, M < n → Fock.numberFormEmbedding x n = 0) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField x k ∈ Analysis.HilbertSum.finiteSectorDomain Fock.Sector := by
  filter_upwards [annihilationField_finite_bound_ae x M hx] with k hk
  exact (Analysis.HilbertSum.finiteSectorDomain_iff Fock.Sector _).mpr ⟨M,hk⟩

theorem annihilationField_core_ae (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift u) k ∈ Fock.Core.domain := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := Fock.Core.domain_support u
  have hfin : ∀ n, M < n → Fock.numberFormEmbedding (Fock.Core.numberLift u) n = 0 := by
    simpa only [Fock.Core.numberLift_embedding] using hfinite
  have hs (n : ℕ) := Fock.Core.sectorCurrying_bounded_support n ((u : Fock.Space) (n+1))
    (R : ℝ) (hsupport (n+1))
  have ha := Fock.annihilationField_scaled_common_ae (Fock.Core.numberLift u)
  rw [Fock.Core.numberLift_embedding] at ha
  filter_upwards [annihilationField_finite_bound_ae (Fock.Core.numberLift u) M hfin,
    ha, ae_all_iff.mpr hs] with k hf ha hs
  apply Fock.Core.domain_mem_of_support M R hM hR _ hf
  intro n
  rw [ha n, map_smul]
  filter_upwards [hs n, Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ)
    (Energy.physicalSector n (Fock.Currying.curry n ((u : Fock.Space) (n+1)) k))] with K hK hsmul
  intro hout
  simp only [Pi.smul_apply] at hsmul
  rw [hsmul, hK hout, smul_zero]

end WeakCoupling.Fock.Commutators
