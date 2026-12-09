module

public import WeakCoupling.Resolvent.Auxiliary.Anchors
public import WeakCoupling.GroundState.Construction

/-!
# Uniform auxiliary-resolvent bounds

The auxiliary resolvents satisfy common norm and positivity bounds throughout the reference-energy interval. At zero momentum and the ground energy, their self-energy equals the ground energy.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

theorem resolvent_bounds_uniform : 0 < resolventConstant ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (p : Fock.Momentum) (n : ℕ) (_hn : n ≤ 2)
      (g : ℝ) (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2),
      ‖interactionOperator g n e p he.2‖ ≤ resolventConstant * |g| ∧
      ‖physicalFreeInverse n e p he.2‖ ≤ 1 ∧
      ‖normalizedInverse g n e p he.2 hg hsmall‖ ≤ 2 ∧
      ‖resolvent n e p he g hg hsmall‖ ≤ 2 ∧
      (∀ f : Hamiltonian.HighSectorSpace n, 0 ≤ (⟪f,resolvent n e p he g hg hsmall f⟫_ℂ).re) ∧
      LinearPMap.IsResolvent (Hamiltonian.compressed g (-p) n none) ((e-1+(n : ℝ) : ℝ) : ℂ)
        (resolvent n e p he g hg hsmall) := by
  refine ⟨resolventConstant_pos,?_⟩
  intro e he p n hn g hg hsmall
  exact ⟨interactionOperator_norm_le g n e p he.2 hg,
    physicalFreeInverse_norm_le n e p he.2,
    normalizedInverse_norm_le g n e p he.2 hg hsmall,
    resolvent_norm_le n e p he g hg hsmall,
    resolvent_nonnegative n e p he g hg hsmall,
    resolvent_isResolvent n e p hn he g hg hsmall⟩

theorem selfEnergy_zero_groundEnergy : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hsmall : resolventConstant * |g| ≤ 1/2,
      selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) 0 he g hg hsmall =
        LinearPMap.groundEnergy (hamiltonian g 0) := by
  obtain ⟨sSP,hsSP,hSP⟩ := GroundState.ground_state
  obtain ⟨sNum,hsNum,hNum⟩ := GroundState.root_uniform_smallness
  obtain ⟨a,ha,haC⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) resolventConstant
  let s := min sSP (min sNum a)
  have hs : 0 < s := lt_min hsSP (lt_min hsNum ha)
  refine ⟨s,hs,?_⟩
  intro g hg
  have hgSP : |g| < sSP := hg.trans_le (min_le_left _ _)
  have hgNum : |g| < sNum := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hga : |g| < a := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hgc,hthr,hleft,hup,hlower,hroot,hrest⟩ := hSP g hgSP 0 (by simp)
  obtain ⟨hgcNum,hL,hquad⟩ := hNum g hgNum
  have he0 : LinearPMap.groundEnergy (hamiltonian g 0) ≤ 0 := by
    simpa only [norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hup
  have heI : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0 := by
    exact ⟨by linarith,he0⟩
  have hg1 : |g| ≤ 1 := hgc.trans (by norm_num)
  have hM : resolventConstant * |g| ≤ 1/2 :=
    ((mul_le_mul_of_nonneg_left hga.le resolventConstant_pos.le).trans_lt haC).le
  refine ⟨heI,hg1,hM,?_⟩
  exact selfEnergy_zero_of_vacuum_root (LinearPMap.groundEnergy (hamiltonian g 0)) heI g hgc hM hthr hroot

end WeakCoupling.Resolvent.Auxiliary
