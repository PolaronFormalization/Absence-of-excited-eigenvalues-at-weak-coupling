module

public import WeakCoupling.Fock.Core.Basic

/-!
# Particle projections preserve the core

The vacuum lies in the bounded-momentum core. Projections onto one sector, finitely many
low sectors, or the complementary high sectors preserve the core.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Core

theorem vacuum_mem : Fock.vacuum ∈ domain := by
  refine ⟨1,1,le_rfl,le_rfl,?_⟩
  apply lp.ext
  funext n
  rw [projection_apply]
  cases n with
  | zero => rfl
  | succ n => simp [Fock.vacuum_succ]

theorem sectorProjection_mem (m : ℕ) (u : domain) :
    _root_.Fock.sectorProjection m u ∈ domain := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := domain_support u
  apply domain_mem_of_support M R hM hR
  · intro n hn
    rw [_root_.Fock.sectorProjection_apply]
    by_cases hnm : n = m
    · subst n
      rw [lp.single_apply_self, hfinite m hn]
    · exact lp.single_apply_ne _ _ _ hnm
  · intro n
    rw [_root_.Fock.sectorProjection_apply]
    by_cases hnm : n = m
    · subst n
      rw [lp.single_apply_self]
      exact hsupport m
    · rw [lp.single_apply_ne _ _ _ hnm, map_zero]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk

theorem cutoff_mem (m : ℕ) (u : domain) :
    _root_.Fock.cutoff m u ∈ domain := by
  change lp.truncation Fock.Sector m (u : Fock.Space) ∈ domain
  rw [lp.truncation_sum]
  apply Submodule.sum_mem
  intro n hn
  exact sectorProjection_mem n u

theorem highSectorProjection_mem (m : ℕ) (u : domain) :
    Fock.highSectorProjection m u ∈ domain := by
  cases m with
  | zero => exact u.property
  | succ m =>
    change (u : Fock.Space) - _root_.Fock.cutoff m u ∈ domain
    exact domain.sub_mem u.property (cutoff_mem m u)

end WeakCoupling.Fock.Core
