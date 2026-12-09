module

public import WeakCoupling.WeightedEquation.Solution.Existence
public import WeakCoupling.Symmetry.Annihilation

/-!
# Reflection

Measure-preserving reflection on the unchanged real L∞ quotient. Quadratic vanishing of
the weighted solution from reflection symmetry and second-difference estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Regularity

/-- Measure-preserving reflection on the unchanged real L-infinity quotient. -/
def linftyReflection : Lp ℝ ⊤ (volume : Measure Fock.Momentum) →ₗᵢ[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun q : Fock.Momentum => -q) Analysis.Measure.space_negation_preserving

theorem linftyReflection_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    linftyReflection f =ᵐ[volume] (fun q => f (-q)) :=
  Lp.coeFn_compMeasurePreserving f Analysis.Measure.space_negation_preserving

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem normalizedKernel_zero_reflection (q r : Fock.Momentum) :
    WeightedEquation.Operator.normalizedKernel e he g hg hs 0 (-q) (-r) = WeightedEquation.Operator.normalizedKernel e he g hg hs 0 q r := by
  have hF := Kernel.Cancellation.remainderKernel_reflection e he g hg hs 0 q r
  simp only [neg_zero] at hF
  simp only [WeightedEquation.Operator.normalizedKernel,neg_eq_zero,Analysis.Measure.omega,norm_neg,Analysis.Measure.muDensity,add_zero,hF]

theorem normalizedSource_zero_reflection (q : Fock.Momentum) :
    WeightedEquation.Operator.normalizedSource e he g hg hs 0 (-q) = WeightedEquation.Operator.normalizedSource e he g hg hs 0 q := by
  simp only [WeightedEquation.Operator.normalizedSource,neg_eq_zero,Analysis.Measure.omega,norm_neg,
    Kernel.Cancellation.psi_zeroMomentum_even e he g hg hs q]

theorem normalizedIntegral_zero_reflection
    (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) :
    WeightedEquation.Operator.normalizedIntegral e he g hg hs 0 (linftyReflection f) q =
      WeightedEquation.Operator.normalizedIntegral e he g hg hs 0 f (-q) := by
  unfold WeightedEquation.Operator.normalizedIntegral
  calc
    _ = ∫ r,WeightedEquation.Operator.normalizedKernel e he g hg hs 0 q r*f (-r) := by
      apply integral_congr_ae
      filter_upwards [linftyReflection_ae f] with r hr
      rw [hr]
    _ = ∫ r,WeightedEquation.Operator.normalizedKernel e he g hg hs 0 q (-r)*f r := by
      have h := Analysis.Measure.space_negation_preserving.integral_comp (MeasurableEquiv.neg Fock.Momentum).measurableEmbedding
        (fun r => WeightedEquation.Operator.normalizedKernel e he g hg hs 0 q r*f (-r))
      simpa only [neg_neg] using h.symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by
        have h := normalizedKernel_zero_reflection e he g hg hs (-q) r
        simp only [neg_neg] at h
        exact congrArg (fun z : ℝ => z*f r) h)

theorem linftyOperator_zero_reflection (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) (linftyReflection f) =
      linftyReflection (WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) f) := by
  have hneg := Analysis.Measure.space_negation_preserving.quasiMeasurePreserving.ae
    (WeightedEquation.Operator.linftyOperator_ae e he g hg hs 0 (by simp) f)
  apply Lp.ext
  filter_upwards [WeightedEquation.Operator.linftyOperator_ae e he g hg hs 0 (by simp) (linftyReflection f),
    linftyReflection_ae (WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) f),hneg] with q hl hr hneg
  rw [hl,hr,hneg]
  exact normalizedIntegral_zero_reflection e he g hg hs f q

theorem linftySource_zero_reflection :
    linftyReflection (WeightedEquation.Operator.linftySource e he g hg hs 0 (by simp)) =
      WeightedEquation.Operator.linftySource e he g hg hs 0 (by simp) := by
  have hneg := Analysis.Measure.space_negation_preserving.quasiMeasurePreserving.ae
    (WeightedEquation.Operator.linftySource_ae e he g hg hs 0 (by simp))
  apply Lp.ext
  filter_upwards [linftyReflection_ae (WeightedEquation.Operator.linftySource e he g hg hs 0 (by simp)),
    WeightedEquation.Operator.linftySource_ae e he g hg hs 0 (by simp),hneg] with q hr hs0 hneg
  rw [hr,hneg,hs0,normalizedSource_zero_reflection]

end WeakCoupling.WeightedEquation.Regularity
