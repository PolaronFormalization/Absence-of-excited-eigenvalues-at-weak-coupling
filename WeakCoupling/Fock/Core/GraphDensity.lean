module

public import WeakCoupling.Fock.Core.Density

/-!
# Weighted density of the bounded-momentum core

Bounded-momentum projections commute with weighted physical embeddings. Strong cutoff
convergence therefore gives density of core vectors in the corresponding weighted
coordinate space.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace WeakCoupling.Fock.Core

theorem projection_ae (M R n : ℕ) (u : Fock.Space) :
    Energy.physicalSector n (projection M R u n) =ᵐ[Fock.sectorMeasure n]
      (fun k => (if n ≤ M then configurationIndicator n (R : ℝ) k else 0) *
        Energy.physicalSector n (u n) k) := by
  rw [projection_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    filter_upwards [sectorCutoff_ae (R : ℝ) n (u n)] with k hk
    simpa only [ite_eq_left hn, smul_eq_mul] using hk.symm
  · rw [ite_eq_right hn, map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with k hk
    simp only [Pi.zero_apply] at hk
    simp only [ite_eq_right hn, zero_mul, hk]

/-- A bounded coordinate cutoff commutes with every weighted embedding
whose multiplication identity is supplied. No unbounded multiplier is applied
to a vector outside its domain. -/
theorem weightedEmbedding_boundedMomentumProjection
    (j : Fock.Space →L[ℂ] Fock.Space)
    (w : ∀ n, Fock.Configuration n → ℝ) (hw : ∀ n k, 0 < w n k)
    (hj : ∀ x n, (fun k => (w n k : ℂ) * Energy.physicalSector n (j x n) k)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (x n))
    (M R : ℕ) (x : Fock.Space) :
    j (projection M R x) = projection M R (j x) := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  filter_upwards [hj (projection M R x) n, hj x n,
    projection_ae M R n x,
    projection_ae M R n (j x)] with k h1 h2 h3 h4
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw n k)))
  rw [h1, h3, h4, ← h2]
  ring

theorem weightedEmbedding_core_dense
    (j : Fock.Space →L[ℂ] Fock.Space)
    (w : ∀ n, Fock.Configuration n → ℝ) (hw : ∀ n k, 0 < w n k)
    (hj : ∀ x n, (fun k => (w n k : ℂ) * Energy.physicalSector n (j x n) k)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (x n)) :
    Dense {x : Fock.Space | j x ∈ domain} := by
  intro x
  apply mem_closure_of_tendsto (projection_tendsto x)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  rw [weightedEmbedding_boundedMomentumProjection j w hw hj]
  exact ⟨R,R,hR,hR,projection_idempotent R R (j x)⟩

end WeakCoupling.Fock.Core
