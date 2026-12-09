module

public import MathPhys

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Indicator tensors in product L² spaces

The L² maps associated with product coordinates agree on indicator tensors. These
identities supply concrete representatives when scalar and vector-valued product
functions are compared.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Analysis.L2

section ProductNorm
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma compLp_indicatorConst {s : Set X} (hs : MeasurableSet s) (hf : μ s ≠ ∞)
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K] (T : H →L[ℂ] K) (u : H) :
    T.compLp (indicatorConstLp 2 hs hf u) = indicatorConstLp 2 hs hf (T u) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLp (indicatorConstLp 2 hs hf u),
    (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := u)),
    (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hf) (c := T u))] with x hx hu ht
  rw [hx,hu,ht]
  by_cases h : x ∈ s
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h,map_zero]

lemma simpleTensor_indicatorConst {s : Set X} (hs : MeasurableSet s) (hf : μ s ≠ ∞) (u : H) :
    (ContinuousLinearMap.toSpanSingleton ℂ u).compLp (indicatorConstLp 2 hs hf (1 : ℂ)) =
      indicatorConstLp 2 hs hf u := by
  rw [compLp_indicatorConst]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,one_smul]

end ProductNorm

end WeakCoupling.Analysis.L2