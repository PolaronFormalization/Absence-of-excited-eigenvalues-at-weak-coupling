module

public import WeakCoupling.Cutoff.Inverse.SourceError
public import WeakCoupling.Interaction.VacuumColumn

/-!
# Convergence of the source solutions

The quantitative inverse and source-load errors vanish as the ultraviolet cutoff tends
to infinity. Hence the cutoff source solutions converge in the fixed energy norm.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem referenceSourceSolution_tendsto :
    Tendsto (fun Λ : Analysis.PositiveCutoff => referenceSourceSolution n e p0 p hn he g hg hsmall Λ)
      atTop (𝓝 (singularReferenceSourceSolution n e p0 p hn he g hg hsmall)) := by
  let R := ‖p0-p‖
  let S := ‖p‖
  let C := (12*(1+R^2))*(Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g| *
      Energy.momentumChangeConstant (-p) (-p0)) +
    (72*(1+R^2)*Interaction.LiebYamazaki.tailConstant*|g|)*‖singularReferenceSourceLoad g p0 p n‖
  have htail : Tendsto (fun Λ : Analysis.PositiveCutoff => (Real.sqrt Λ.val)⁻¹)
      atTop (𝓝 (0 : ℝ)) := by
    have hi := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
      Interaction.positiveCutoff_coe_tendsto
    have hs := (Real.continuous_sqrt.tendsto 0).comp hi
    change Tendsto (fun Λ : Analysis.PositiveCutoff => Real.sqrt (Λ.val⁻¹))
      atTop (𝓝 (Real.sqrt (0 : ℝ))) at hs
    simpa only [Real.sqrt_inv,Real.sqrt_zero] using hs
  have hrate : Tendsto (fun Λ : Analysis.PositiveCutoff => C*(Real.sqrt Λ.val)⁻¹)
      atTop (𝓝 (0 : ℝ)) := by simpa only [mul_zero] using htail.const_mul C
  have hlarge : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, max 1 (2*S) ≤ Λ.val :=
    Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop (max 1 (2*S)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun Λ => norm_nonneg
    (referenceSourceSolution n e p0 p hn he g hg hsmall Λ -
      singularReferenceSourceSolution n e p0 p hn he g hg hsmall))) _ hrate
  filter_upwards [hlarge] with Λ hΛ
  have hb := referenceSourceSolution_error n e p0 p hn he g hg hsmall Λ
    ((le_max_left 1 (2*S)).trans hΛ) R S (norm_nonneg _) le_rfl le_rfl hΛ
  calc
    _ ≤ _ := hb
    _ = C*(Real.sqrt Λ.val)⁻¹ := by dsimp only [C]; ring

end WeakCoupling.Cutoff.Inverse
