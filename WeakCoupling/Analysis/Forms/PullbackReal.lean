module

public import WeakCoupling.Analysis.Forms.PullbackBilinear
public import WeakCoupling.Analysis.RealOperators.Normed
public import WeakCoupling.Analysis.RealOperators.Topological
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Real bilinearity of form pullbacks

The Riesz operator of a pulled-back bounded form is a bounded real-bilinear function of the two maps. Smooth parameter-dependent maps therefore give a smooth operator family.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Analysis.Forms

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ H] [NormedSpace ℝ V]
    [SMulCommClass ℂ ℝ H] [SMulCommClass ℂ ℝ V]
    [IsScalarTower ℝ ℂ H] [IsScalarTower ℝ ℂ V]
    [ContinuousSMul ℝ (H →L[ℂ] V)]
    [ContinuousSMul ℝ ((H →L[ℂ] V) →L[ℂ] (H →L[ℂ] H))]

def formSandwichReal (a : MathPhys.BoundedForm V) :
    (H →L[ℂ] V) →L[ℝ] ((H →L[ℂ] V) →L[ℝ] (H →L[ℂ] H)) := by
  let R : ((H →L[ℂ] V) →L[ℂ] (H →L[ℂ] H)) →L[ℝ]
      ((H →L[ℂ] V) →L[ℝ] (H →L[ℂ] H)) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (H →L[ℂ] V) (H →L[ℂ] H) ℝ ℝ).toContinuousLinearMap
  exact R.comp (Analysis.RealOperators.conjugateLinearRealTopology (formSandwichConjugate (H := H) (V := V) a))

@[simp] theorem formSandwichReal_apply (a : MathPhys.BoundedForm V) (A B : H →L[ℂ] V) :
    formSandwichReal a A B = formRepresentative (boundedFormPullback a A B) := rfl

theorem formSandwichReal_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : MathPhys.BoundedForm V) (k : ℕ) (f g : X → H →L[ℂ] V)
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x => formSandwichReal a (f x) (g x)) := by
  have h : ContDiff ℝ k (fun x => ((formSandwichReal (H := H) (V := V) a) (f x)) (g x)) := by
    simpa only [Function.comp_apply] using!
      ((formSandwichReal (H := H) (V := V) a).contDiff.comp hf).clm_apply hg
  exact h

end WeakCoupling.Analysis.Forms