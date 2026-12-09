module

public import WeakCoupling.Energy.Domains.Weights

/-!
# Sector projections on weighted domains

The coordinate projections onto fixed particle sectors extend to contractions of the
weighted Fock domain. They commute with the physical inclusion, so physical sector
projections preserve that domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

section Weights
variable (w : ∀ n, Fock.Configuration n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)

def weightedSectorProjection (m : ℕ) :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) →L[ℂ]
      Analysis.WeightedDomain (weightedGraph w hw hw1 hp) :=
  (coordinates w hw hw1 hp).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((_root_.Fock.sectorProjection m).comp (coordinates w hw hw1 hp).toLinearIsometry.toContinuousLinearMap)

theorem weightedSectorProjection_norm_le (m : ℕ)
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    ‖weightedSectorProjection w hw hw1 hp m u‖ ≤ ‖u‖ := by
  change ‖(coordinates w hw hw1 hp).symm
    (_root_.Fock.sectorProjection m (coordinates w hw hw1 hp u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (Fock.sectorProjection_norm_le m _).trans_eq ((coordinates w hw hw1 hp).norm_map u)

theorem weightedSectorProjection_intertwines (m : ℕ)
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    inclusion w hw hw1 hp (weightedSectorProjection w hw hw1 hp m u) =
      _root_.Fock.sectorProjection m (inclusion w hw hw1 hp u) := by
  let G := sectorWeightGraph w hw hw1 hp
  change Energy.sumGraphEmbedding G
    (coordinates w hw hw1 hp ((coordinates w hw hw1 hp).symm
      (_root_.Fock.sectorProjection m (coordinates w hw hw1 hp u)))) =
    _root_.Fock.sectorProjection m (Energy.sumGraphEmbedding G (coordinates w hw hw1 hp u))
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext n
  change (G n).embedding ((_root_.Fock.sectorProjection m (coordinates w hw hw1 hp u)) n) = _
  rw [_root_.Fock.sectorProjection_apply, _root_.Fock.sectorProjection_apply]
  by_cases hn : n = m
  · subst n
    simp only [lp.single_apply_self]
    rfl
  · rw [lp.single_apply_ne _ _ _ hn, lp.single_apply_ne _ _ _ hn, map_zero]

theorem weightedDomain_sectorProjection_mem (m : ℕ) (u : Fock.Space)
    (hu : u ∈ (weightedGraph w hw hw1 hp).domain) :
    _root_.Fock.sectorProjection m u ∈ (weightedGraph w hw hw1 hp).domain := by
  let x : Analysis.WeightedDomain (weightedGraph w hw hw1 hp) := ⟨u,hu⟩
  have he := weightedSectorProjection_intertwines w hw hw1 hp m x
  rw [inclusion_apply] at he
  have hx : inclusion w hw hw1 hp x = u := inclusion_apply w hw hw1 hp x
  rw [hx] at he
  exact he ▸ (weightedSectorProjection w hw hw1 hp m x).property

end Weights
end WeakCoupling.Energy.Domains
