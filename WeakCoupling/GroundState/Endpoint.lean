module

public import WeakCoupling.GroundState.Completion

/-!
# Endpoint

The left endpoint sign follows from the full-form lower bound on the nonzero Schur
vector.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem schurFunction_lowerEndpoint (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (hminus : -1 < Interaction.Sectors.nonvacuumThreshold g) (hsmall : Interaction.Sectors.sectorEnergyConstant*|g|^2 < 1) :
    0 < schurFunction g P hg ⟨-1,hminus⟩ := by
  let lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g) := ⟨-1,hminus⟩
  let u := schurVectorEnergy g P hg lam
  have hb := Interaction.Sectors.fiberForm_global_lower g P u hg
  have hn : 0 < ‖Energy.embedding P u‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (schurVector_embedding_ne_zero g P hg lam))
  have hi : (⟪Energy.embedding P u,Energy.embedding P u⟫_ℂ).re =
      ‖Energy.embedding P u‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P u)).symm
  have hc := congrArg Complex.re (schurVector_completion g P hg lam)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hc
  change ((Hamiltonian.form g P none).form u u).re -
      (-1)* (⟪Energy.embedding P u,Energy.embedding P u⟫_ℂ).re =
      schurFunction g P hg lam at hc
  rw [hi] at hc
  have hp : 0 < (1-Interaction.Sectors.sectorEnergyConstant*|g|^2)*‖Energy.embedding P u‖^2 :=
    mul_pos (sub_pos.mpr hsmall) hn
  change 0 < schurFunction g P hg lam
  nlinarith

end WeakCoupling.GroundState
