module

public import WeakCoupling.Kernel.Construction.BoundsDiagonalContinuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.Basic

/-!
# Convergence of the diagonal integrals

A uniform L² pairing majorant justifies dominated convergence for the translated diagonal correction along the full positive-cutoff filter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

local instance diagonalPositiveOrderTopology : OrderTopology Analysis.PositiveCutoff :=
  orderTopology_of_ordConnected (t := Set.Ioi (0 : ℝ))

theorem cutoff_atTop_countablyGenerated :
    (atTop : Filter Analysis.PositiveCutoff).IsCountablyGenerated := by
  infer_instance

local instance diagonalCutoffFilterCountable :
    (atTop : Filter Analysis.PositiveCutoff).IsCountablyGenerated :=
  cutoff_atTop_countablyGenerated

theorem cutoffThresholdDiagonal_integral_tendsto (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (f h : Fock.OneParticleSpace) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff =>
      ∫ q, (starRingEnd ℂ) (f q)*cutoffThresholdDiagonal e he g hg hs Lambda (q-P)*h q) atTop
      (𝓝 (∫ q, (starRingEnd ℂ) (f q)*(-(Resolvent.Auxiliary.selfEnergy e (q-P) he g hg hs : ℂ))*h q)) := by
  obtain ⟨C,hC,hBound⟩ := cutoffThresholdDiagonal_uniform
  let B := fun q : Fock.Momentum => (C*g^2)*‖⟪f q,h q⟫_ℂ‖
  have hBI : Integrable B volume := (L2.integrable_inner (𝕜 := ℂ) f h).norm.const_mul (C*g^2)
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall (fun Lambda =>
      (cutoffThresholdDiagonal_shift_integrable e he g hg hs Lambda P f h).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro Lambda
    exact Eventually.of_forall (fun q => by
      simp only [B,norm_mul,RCLike.norm_conj,RCLike.inner_apply']
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBound g e he hg hs Lambda (q-P)) (norm_nonneg (f q)))
        (norm_nonneg (h q))
      exact hb.trans_eq (by ring))
  · exact hBI
  · exact Eventually.of_forall (fun q =>
      (tendsto_const_nhds.mul (cutoffThresholdDiagonal_tendsto e he g hg hs (q-P))).mul tendsto_const_nhds)

end WeakCoupling.Kernel.Construction
