module

public import WeakCoupling.Cutoff.Inverse.SourceConvergence
public import WeakCoupling.Cutoff.Inverse.SourceTransport

/-!
# Uniform convergence of source solutions on momentum balls

The source-solution error bound is uniform when the total momentum remains in a fixed
ball. This yields uniform convergence in the reference energy space.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem referenceSourceSolution_uniform_on_ball (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => referenceSourceSolution n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => singularReferenceSourceSolution n e p0 p hn he g hg hsmall)
      atTop {p : Fock.Momentum | ‖p0-p‖ ≤ R} := by
  let H := singularSourceLoad g (-p0) n
  let C := (12*(1+R^2))*Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g| +
    (72*(1+R^2)*Interaction.LiebYamazaki.tailConstant*|g|)*‖H‖
  have htail : Tendsto (fun Λ : Analysis.PositiveCutoff => (Real.sqrt Λ.val)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp Interaction.positiveCutoff_coe_tendsto)
    change Tendsto (fun Λ : Analysis.PositiveCutoff => Real.sqrt (Λ.val⁻¹)) atTop (𝓝 (Real.sqrt (0 : ℝ))) at hs
    simpa only [Real.sqrt_inv,Real.sqrt_zero] using hs
  have hrate : Tendsto (fun Λ : Analysis.PositiveCutoff => C*(Real.sqrt Λ.val)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using htail.const_mul C
  have hlarge : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, max 1 (2*‖p0‖) ≤ Λ.val :=
    Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop _)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hsmallrate := (tendsto_order.1 hrate).2 eps heps
  filter_upwards [hlarge,hsmallrate] with Λ hΛ hrateΛ
  intro p hp
  rw [dist_comm,dist_eq_norm]
  let Q := referenceInverse n e p0 p hn he g hg hsmall Λ
  let T := singularReferenceInverse n e p0 p hn he g hg hsmall
  let F := referenceSourceLoad g p0 p n Λ.val
  let z := Analysis.Forms.loadRiesz F
  let w := Analysis.Forms.loadRiesz H
  have hid : referenceSourceSolution n e p0 p hn he g hg hsmall Λ -
      singularReferenceSourceSolution n e p0 p hn he g hg hsmall = Q (z-w)+(Q-T) w := by
    change Q z-T (Analysis.Forms.loadRiesz (singularReferenceSourceLoad g p0 p n)) = _
    rw [singularReferenceSourceLoad_eq,Q.map_sub]
    change Q z-T w = (Q z-Q w)+(Q w-T w)
    abel
  have hz : ‖z-w‖ = ‖F-H‖ := by
    have hmap := (Analysis.Forms.loadRieszLinearIsometry (V := Hamiltonian.HighEnergySpace (-p0) n)).map_sub F H
    change Analysis.Forms.loadRiesz (F-H) = z-w at hmap
    rw [←hmap]
    exact Analysis.Forms.loadRiesz_norm (F-H)
  have hF : ‖F-H‖ ≤ Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ.val := by
    have hh := referenceSourceLoad_reference_error g Λ.val p0 p n hΛ
    rw [singularReferenceSourceLoad_eq] at hh
    exact hh
  have hb : ‖referenceSourceSolution n e p0 p hn he g hg hsmall Λ -
      singularReferenceSourceSolution n e p0 p hn he g hg hsmall‖ ≤ C*(Real.sqrt Λ.val)⁻¹ := by
    rw [hid]
    calc
      _ ≤ ‖Q (z-w)‖+‖(Q-T) w‖ := norm_add_le _ _
      _ ≤ ‖Q‖*‖z-w‖+‖Q-T‖*‖w‖ := add_le_add (Q.le_opNorm _) ((Q-T).le_opNorm _)
      _ = ‖Q‖*‖F-H‖+‖Q-T‖*‖H‖ := by rw [hz,Analysis.Forms.loadRiesz_norm]
      _ ≤ (12*(1+R^2))*(Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ.val) +
          (72*(1+R^2)*Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val)*‖H‖ := add_le_add
        (mul_le_mul (referenceInverse_norm_le n e p hn he g hg hsmall p0 Λ R hR hp)
          hF (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right
          (referenceInverse_error n e p0 p hn he g hg hsmall Λ ((le_max_left _ _).trans hΛ) R hR hp)
          (norm_nonneg H))
      _ = _ := by dsimp only [C]; ring
  exact hb.trans_lt hrateΛ

end WeakCoupling.Cutoff.Inverse
