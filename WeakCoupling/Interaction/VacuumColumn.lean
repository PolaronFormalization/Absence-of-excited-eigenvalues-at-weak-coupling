module

public import WeakCoupling.Interaction.Vacuum
public import WeakCoupling.Fock.Commutators.CutoffAction

/-!
# Vacuum Column

The singular interaction couples the vacuum only to the one-phonon sector. The resulting
column equals the singular source load.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace WeakCoupling.Interaction

theorem cutoffFiberSourceLoad_eq_inner (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum) (w : EnergySpace P) :
    Energy.cutoffSourceLoad g P Λ w =
      ⟪Fock.oneParticleExtraction (Energy.embedding P w),cutoffFormFactorL2 g Λ hΛ⟫_ℂ := by
  change Energy.fockWeightedSourceLoad P (fun k => (Froehlich.Signed.cutoffFormFactor g Λ k : ℂ))
    (Energy.cutoffSource_quotient_memLp g Λ P) w = _
  rw [Energy.fockWeightedSourceLoad_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoffFormFactorL2_ae g Λ hΛ] with k hk
  rw [RCLike.inner_apply',hk]

theorem cutoffForm_vacuum_column (g : ℝ) (P : Fock.Momentum)
    (Λ : Analysis.PositiveCutoff) (w : EnergySpace P) :
    cutoffForm g Λ.val Λ.property P w (vacuumEnergyLift P) = Energy.cutoffSourceLoad g P Λ.val w := by
  change cutoffForm g Λ.val Λ.property P w (Fock.Core.energyLift P vacuumCore) = _
  rw [Fock.Commutators.cutoffInteractionForm_core_second,fieldRestriction_vacuum]
  have hi : ⟪Energy.embedding P w,Fock.oneParticleInclusion (cutoffFormFactorL2 g Λ.val Λ.property)⟫_ℂ =
      ⟪Fock.oneParticleExtraction (Energy.embedding P w),cutoffFormFactorL2 g Λ.val Λ.property⟫_ℂ := by
    simpa only [Complex.star_def,inner_conj_symm] using congrArg (starRingEnd ℂ)
      (Fock.oneParticleInclusion_pairing (cutoffFormFactorL2 g Λ.val Λ.property) (Energy.embedding P w))
  exact hi.trans (cutoffFiberSourceLoad_eq_inner g Λ.val Λ.property P w).symm

theorem positiveCutoff_coe_tendsto :
    Tendsto (fun Λ : Analysis.PositiveCutoff => (Λ : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  refine eventually_atTop.mpr ⟨⟨max R 1,zero_lt_one.trans_le (le_max_right _ _)⟩,?_⟩
  intro Λ hΛ
  change max R 1 ≤ Λ.val at hΛ
  exact (le_max_left R 1).trans hΛ

theorem form_vacuum_column (g : ℝ) (P : Fock.Momentum) (w : EnergySpace P) :
    form g P w (vacuumEnergyLift P) = Energy.sourceLoad g P w := by
  have hf := Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g P) w (vacuumEnergyLift P)
  have hl : Tendsto (fun Λ : ℝ => Energy.cutoffSourceLoad g P Λ w) atTop
      (𝓝 (Energy.sourceLoad g P w)) :=
    ((ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) w).continuous.tendsto (Energy.sourceLoad g P)).comp
      (Energy.cutoffSourceLoad_tendsto g P)
  have he : (fun Λ : Analysis.PositiveCutoff =>
      cutoffForm g Λ.val Λ.property P w (vacuumEnergyLift P)) =
      (fun Λ : Analysis.PositiveCutoff => Energy.cutoffSourceLoad g P Λ.val w) :=
    funext (fun Λ => cutoffForm_vacuum_column g P Λ w)
  rw [he] at hf
  exact tendsto_nhds_unique hf (hl.comp positiveCutoff_coe_tendsto)

end WeakCoupling.Interaction
