module

public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Tactic

/-!
# L² representatives and norm identities

Measurable functions with integrable squared norm define L² equivalence classes. Their
representatives agree almost everywhere with the original functions, and the norm of a
difference is the integral of its squared pointwise norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace WeakCoupling.Analysis

variable {K X E : Type*} [RCLike K] [MeasurableSpace X] [NormedAddCommGroup E]
  [NormedSpace K E] {μ : Measure X}

variable [MeasurableSpace K] [BorelSpace K]

omit [MeasurableSpace K] [BorelSpace K]

def l2Class {f : X → E} (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) μ) : Lp E 2 μ :=
  ((memLp_two_iff_integrable_sq_norm hm).mpr hi).toLp f

omit [NormedSpace K E] in
lemma l2Class_ae {f : X → E} (hm : AEStronglyMeasurable f μ)
    (hi : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    l2Class hm hi =ᵐ[μ] f := MemLp.coeFn_toLp _

section InnerProduct
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜

lemma l2_class_sub_norm_sq {f g : X → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  rw [MathPhys.L2.norm_sq (𝕜 := 𝕜)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp,
    hg.coeFn_toLp] with x hs hfx hgx
  simp only [Pi.sub_apply] at hs
  rw [hs, hfx, hgx]
end InnerProduct

end WeakCoupling.Analysis
