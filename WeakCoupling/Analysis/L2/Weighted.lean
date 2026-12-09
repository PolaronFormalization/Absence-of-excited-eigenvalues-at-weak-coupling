module

public import MathPhys
public import WeakCoupling.Analysis.L2.Dominated
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Cutoffs in weighted L² spaces

Multiplication by a measurable indicator is a contraction on the weighted L²
coordinates. Exhausting the measure space by cutoff sets converges strongly to the
identity.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.Analysis

variable {X : Type*} [MeasurableSpace X]

namespace WeightedL2

variable {H : Type*} [NormedAddCommGroup H] {w : X → ℝ} {μ : Measure X}
variable [InnerProductSpace ℂ H]

def cutoff (s : Set X) (hs : MeasurableSet s) :
    MathPhys.WeightedL2 H w μ →L[ℂ] MathPhys.WeightedL2 H w μ :=
  MathPhys.L2.boundedMultiplier (s.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hs) (C := 1)
    (Eventually.of_forall (fun x => by
      by_cases hx : x ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]))

lemma cutoff_ae (s : Set X) (hs : MeasurableSet s) (f : MathPhys.WeightedL2 H w μ) :
    s.indicator (MathPhys.WeightedL2.coordinates f : X → H) =ᵐ[μ] MathPhys.WeightedL2.coordinates (cutoff s hs f) := by
  have h := MathPhys.L2.boundedMultiplier_ae (s.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hs)
    (C := 1) (Eventually.of_forall (fun x => by
      by_cases hx : x ∈ s <;> simp [hx])) (MathPhys.WeightedL2.coordinates f)
  change s.indicator (MathPhys.WeightedL2.coordinates f : X → H) =ᵐ[μ] _
  convert h using 1
  · ext x
    by_cases hx : x ∈ s <;> simp [hx]
  · rfl

lemma cutoff_tendsto (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n))
    (hex : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n) (f : MathPhys.WeightedL2 H w μ) :
    Tendsto (fun n => cutoff (s n) (hs n) f) atTop (𝓝 f) := by
  obtain ⟨hf, hg, ht⟩ := WeakCoupling.Analysis.dominated_l2_convergence (𝕜 := ℂ)
    (fun n => (Lp.memLp (MathPhys.WeightedL2.coordinates f)).aestronglyMeasurable.indicator (hs n))
    (hex.mono (fun x hx => tendsto_const_nhds.congr' (hx.mono (fun n hn =>
      (Set.indicator_of_mem hn _).symm))))
    (Lp.stronglyMeasurable (MathPhys.WeightedL2.coordinates f)).norm.measurable
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp (MathPhys.WeightedL2.coordinates f)).aestronglyMeasurable).mp (Lp.memLp _))
    (fun n => Eventually.of_forall (fun x => norm_indicator_le_norm_self _ _))
  have heq (n : ℕ) : (hf n).toLp _ = MathPhys.WeightedL2.coordinates (cutoff (s n) (hs n) f) := by
    apply Lp.ext
    exact (hf n).coeFn_toLp.trans (cutoff_ae _ _ f)
  have heqf : hg.toLp _ = MathPhys.WeightedL2.coordinates f := Lp.toLp_coeFn _ _
  simp only [heq, heqf] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

end WeightedL2
end WeakCoupling.Analysis
