module

public import WeakCoupling.Kernel.Construction.BoundsCutoffSource
public import WeakCoupling.PullThrough.Source.SourceConvergence
public import WeakCoupling.SelfEnergy.StaticBounded

/-!
# The diagonal source correction

The diagonal correction is a pairing between the source functional and its inverse-form solution. It has a uniform quadratic coupling bound and converges as the ultraviolet cutoff is removed.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def cutoffThresholdDiagonal (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum) : ℂ :=
  (starRingEnd ℂ) (Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val
    (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda))

theorem cutoffThresholdDiagonal_hilbert (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum) :
    cutoffThresholdDiagonal e he g hg hs Lambda p =
      ⟪Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property),
        Cutoff.Inverse.y e p he Lambda g hg hs
          (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property))⟫_ℂ := by
  change (starRingEnd ℂ) (Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val
    (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda)) =
    ⟪(PullThrough.Source.cutoffOneParticleSource g Lambda : Fock.Space),
      Cutoff.Inverse.extendedResolvent 1 e p he Lambda g hg hs (PullThrough.Source.cutoffOneParticleSource g Lambda : Fock.Space)⟫_ℂ
  rw [PullThrough.Source.cutoffOneParticleSource_load,Cutoff.Inverse.extendedResolvent_on_high,
    ←PullThrough.Source.cutoffEnergy_physical]
  exact inner_conj_symm _ _

private theorem cutoffHighLoad_norm (g : ℝ) (p : Fock.Momentum) (Lambda : Analysis.PositiveCutoff) :
    ‖Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val‖ ≤ ‖Energy.oneParticleSourceLoad g (-p)‖ := by
  have h : ‖Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val‖ ≤ ‖Energy.cutoffSourceLoad g (-p) Lambda.val‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (Energy.cutoffSourceLoad g (-p) Lambda.val).le_opNorm (x : EnergySpace (-p))
  exact h.trans (cutoffSourceLoad_norm_le g Lambda.val (-p))

include he hg hs in
theorem cutoffThresholdDiagonal_norm_le (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum) :
    ‖cutoffThresholdDiagonal e he g hg hs Lambda p‖ ≤ 6*‖Energy.oneParticleSourceLoad g (-p)‖^2 := by
  let F := Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val
  let A := Cutoff.Inverse.energyInverse 1 e p (by norm_num) he g hg hs Lambda
  have hsol : A (Analysis.Forms.loadRiesz F) = Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda :=
    Cutoff.Inverse.energyInverse_load 1 e p (by norm_num) he g hg hs Lambda F
  have hnorm : ‖Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda‖ ≤ 6*‖F‖ := by
    rw [←hsol]
    exact (A.le_opNorm _).trans (by
      rw [Analysis.Forms.loadRiesz_norm]
      exact mul_le_mul_of_nonneg_right (Cutoff.Inverse.energyInverse_norm_le 1 e p (by norm_num) he g hg hs Lambda)
        (norm_nonneg F))
  have hF := cutoffHighLoad_norm g p Lambda
  have h1 : ‖F (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda)‖ ≤ ‖F‖*(6*‖F‖) :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg F))
  have h2 := mul_le_mul hF (mul_le_mul_of_nonneg_left hF (by norm_num : (0:ℝ)≤6))
    (mul_nonneg (by norm_num) (norm_nonneg F)) (norm_nonneg (Energy.oneParticleSourceLoad g (-p)))
  change ‖(starRingEnd ℂ) (F _)‖ ≤ _
  rw [RCLike.norm_conj]
  exact h1.trans (h2.trans_eq (by ring))

theorem cutoffThresholdDiagonal_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum),
      ‖cutoffThresholdDiagonal e he g hg hs Lambda p‖ ≤ C*g^2 := by
  obtain ⟨Cv,hCv,hv⟩ := Energy.sourceLoads_uniform_bound
  refine ⟨6*Cv,by positivity,?_⟩
  intro g e he hg hs Lambda p
  exact (cutoffThresholdDiagonal_norm_le e he g hg hs Lambda p).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hv g (-p)).1 (by norm_num : (0:ℝ)≤6))

theorem cutoffThresholdDiagonal_tendsto (p : Fock.Momentum) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => cutoffThresholdDiagonal e he g hg hs Lambda p)
      atTop (𝓝 (-(Resolvent.Auxiliary.selfEnergy e p he g hg hs : ℂ))) := by
  let F := Symmetry.highFiberSourceLoad g (-p) 1
  let x := Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs
  have hTotal := (Energy.cutoffSourceLoad_tendsto g (-p)).comp Interaction.positiveCutoff_coe_tendsto
  have hLoad : Tendsto (fun Lambda : Analysis.PositiveCutoff => Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val)
      atTop (𝓝 F) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun Lambda => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp hTotal)
    intro Lambda
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    exact (Energy.cutoffSourceLoad g (-p) Lambda.val-Energy.sourceLoad g (-p)).le_opNorm (u : EnergySpace (-p))
  have hRiesz : Tendsto (fun Lambda : Analysis.PositiveCutoff =>
      Analysis.Forms.loadRiesz (Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val)) atTop (𝓝 (Analysis.Forms.loadRiesz F)) :=
    ((Analysis.Forms.loadRieszLinearIsometry (V := Hamiltonian.HighEnergySpace (-p) 1)).continuous.tendsto F).comp hLoad
  have hPair := (PullThrough.Source.cutoffEnergy_tendsto e p he g hg hs).inner (𝕜 := ℂ) hRiesz
  have hVal : F x = -(Resolvent.Auxiliary.selfEnergy e p he g hg hs : ℂ) := by
    rw [SelfEnergy.groundSourceEnergy_bounded_pairing,SelfEnergy.value_bounded_complex,neg_neg]
  have hDual : Tendsto (fun Lambda : Analysis.PositiveCutoff =>
      Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda))
      atTop (𝓝 (F x)) := by
    simpa only [Analysis.Forms.loadRiesz_spec] using hPair
  have hstar := (Complex.conjCLE.continuous.tendsto (F x)).comp hDual
  simpa only [Function.comp_def,cutoffThresholdDiagonal,hVal,map_neg,Complex.conjCLE_apply,Complex.conj_ofReal] using hstar

end WeakCoupling.Kernel.Construction
