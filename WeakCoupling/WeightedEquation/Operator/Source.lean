module

public import WeakCoupling.WeightedEquation.Operator.Linfty

/-!
# Source

Construction of the bounded weighted kernel operator and its source in real L∞, with
uniform norm estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

def kernelBound : ℝ := normalizedKernel_majorant.choose

theorem kernelBound_positive : 0 < kernelBound :=
  normalizedKernel_majorant.choose_spec.1

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

def linftyOperator :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  linftyOperatorWithBound e he g hg hs P hP kernelBound
    kernelBound_positive.le
    (fun q r => normalizedKernel_majorant.choose_spec.2 e he g hg hs P q r hP)

theorem linftyOperator_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    linftyOperator e he g hg hs P hP f =ᵐ[volume]
      normalizedIntegral e he g hg hs P f :=
  linftyOperatorWithBound_ae e he g hg hs P hP kernelBound
    kernelBound_positive.le
    (fun q r => normalizedKernel_majorant.choose_spec.2 e he g hg hs P q r hP) f

theorem linftyOperator_norm_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖linftyOperator e he g hg hs P hP‖ ≤ CW := by
  obtain ⟨CI,hCI,hI⟩ := kernelDensity_integral_uniform
  refine ⟨kernelBound*CI,mul_pos kernelBound_positive hCI,?_⟩
  intro e he g hg hs P hP
  exact (linftyOperatorWithBound_norm_le e he g hg hs P hP kernelBound
    kernelBound_positive.le
    (fun q r => normalizedKernel_majorant.choose_spec.2 e he g hg hs P q r hP)).trans
    (mul_le_mul_of_nonneg_left (hI P hP) kernelBound_positive.le)

/-- The raw formula, not a point-value assertion about the quotient representative. -/
def normalizedSource (q : Fock.Momentum) : ℝ :=
  if q = 0 then 0 else Kernel.Regularity.psi e he g hg hs P q/Analysis.Measure.omega q

theorem normalizedSource_zero : normalizedSource e he g hg hs P 0 = 0 := by
  simp [normalizedSource]

theorem normalizedSource_measurable : Measurable (normalizedSource e he g hg hs P) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    ((Threshold.Operator.kernelPsi_measurable e he g hg hs P).div Analysis.Measure.omega_measurable)

theorem normalizedSource_bound_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖normalizedSource e he g hg hs P q‖ ≤ CW := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.psi_uniform_bound
  refine ⟨C*(5/4 : ℝ),by positivity,?_⟩
  intro e he g hg hs P q hP
  by_cases hq : q = 0
  · rw [hq,normalizedSource_zero,norm_zero]
    positivity
  · have ho : 0 < Analysis.Measure.omega q := lt_min (norm_pos_iff.mpr hq) zero_lt_one
    have hb : |Kernel.Regularity.psi e he g hg hs P q|/Analysis.Measure.omega q ≤ C*(Analysis.Measure.omega q+‖P‖) := by
      apply (div_le_iff₀ ho).mpr
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hB e he g hg hs P q hP
    have hs' : Analysis.Measure.omega q+‖P‖ ≤ (5/4 : ℝ) := by linarith [Analysis.Measure.omega_le_one q]
    simp only [normalizedSource,ite_eq_right hq,Real.norm_eq_abs,abs_div,abs_of_pos ho]
    exact hb.trans (mul_le_mul_of_nonneg_left hs' hC.le)

include hP in
theorem normalizedSource_memLp : MemLp (normalizedSource e he g hg hs P) ⊤ volume := by
  obtain ⟨CW,hCW,hB⟩ := normalizedSource_bound_uniform
  exact memLp_top_of_bound (normalizedSource_measurable e he g hg hs P).aestronglyMeasurable CW
    (Eventually.of_forall (fun q => hB e he g hg hs P q hP))

def linftySource : Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (normalizedSource_memLp e he g hg hs P hP).toLp (normalizedSource e he g hg hs P)

theorem linftySource_ae : linftySource e he g hg hs P hP =ᵐ[volume]
    normalizedSource e he g hg hs P := MemLp.coeFn_toLp _

theorem linftySource_norm_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖linftySource e he g hg hs P hP‖ ≤ CW := by
  obtain ⟨CW,hCW,hB⟩ := normalizedSource_bound_uniform
  refine ⟨CW,hCW,?_⟩
  intro e he g hg hs P hP
  apply linftyReal_norm_le_of_ae_bound _ CW hCW.le
  filter_upwards [linftySource_ae e he g hg hs P hP] with q hq
  rw [hq]
  exact hB e he g hg hs P q hP

end WeakCoupling.WeightedEquation.Operator
