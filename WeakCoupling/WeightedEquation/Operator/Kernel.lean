module

public import WeakCoupling.Threshold.Operator.Kernel

/-!
# Kernel

The real normalized kernel on the existing Lebesgue space. The entire row at q=0 is
prescribed to vanish.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.WeightedEquation.Operator

/-- The real normalized kernel on the existing Lebesgue space. The entire
row at q=0 is prescribed to vanish. -/
def normalizedKernel (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P q r : Fock.Momentum) : ℝ :=
  if q = 0 then 0 else
    (Kernel.Regularity.remainderKernel e he g hg hs P q r/Analysis.Measure.omega q)*Analysis.Measure.muDensity P r*Analysis.Measure.omega r

/-- The only integration density required, including at P=0. -/
def kernelDensity (P r : Fock.Momentum) : ℝ := (Analysis.Measure.omega r)^2*Analysis.Measure.muDensity P r

theorem kernelDensity_nonnegative (P r : Fock.Momentum) :
    0 ≤ kernelDensity P r := mul_nonneg (sq_nonneg _) (Analysis.Measure.muDensity_nonneg P r)

theorem kernelDensity_integrable (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    Integrable (kernelDensity P) volume := by
  obtain ⟨CI,hCI,hB⟩ := Analysis.Measure.omega_moments_uniform
  exact (hB P hP).1.1

theorem kernelDensity_integral_uniform : ∃ CI : ℝ, 0 < CI ∧
    ∀ P : Fock.Momentum, ‖P‖ ≤ 1/4 → ∫ r, kernelDensity P r ≤ CI := by
  obtain ⟨CI,hCI,hB⟩ := Analysis.Measure.omega_moments_uniform
  exact ⟨CI,hCI,fun P hP => (hB P hP).1.2⟩

theorem normalizedKernel_measurable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) :
    Measurable (Function.uncurry (normalizedKernel e he g hg hs P)) := by
  have hF := Threshold.Operator.remainderKernel_measurable e he g hg hs P
  have hq : Measurable (fun qr : Fock.Momentum × Fock.Momentum => Analysis.Measure.omega qr.1) :=
    Analysis.Measure.omega_measurable.comp measurable_fst
  have hr : Measurable (fun qr : Fock.Momentum × Fock.Momentum => Analysis.Measure.omega qr.2) :=
    Analysis.Measure.omega_measurable.comp measurable_snd
  have hm : Measurable (fun qr : Fock.Momentum × Fock.Momentum => Analysis.Measure.muDensity P qr.2) :=
    (Analysis.Measure.muDensity_measurable P).comp measurable_snd
  exact Measurable.ite ((measurableSet_singleton 0).preimage measurable_fst)
    measurable_const (((hF.div hq).mul hm).mul hr)

theorem normalizedKernel_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q r : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖normalizedKernel e he g hg hs P q r‖ ≤ C*kernelDensity P r := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.remainderKernel_uniform_bound
  refine ⟨C,hC,?_⟩
  intro e he g hg hs P q r hP
  by_cases hq : q = 0
  · simp only [normalizedKernel,ite_eq_left hq,norm_zero]
    exact mul_nonneg hC.le (kernelDensity_nonnegative P r)
  · have ho : 0 < Analysis.Measure.omega q := lt_min (norm_pos_iff.mpr hq) zero_lt_one
    have hdiv : |Kernel.Regularity.remainderKernel e he g hg hs P q r/Analysis.Measure.omega q| ≤ C*Analysis.Measure.omega r := by
      rw [abs_div,abs_of_pos ho]
      apply (div_le_iff₀ ho).mpr
      simpa only [mul_assoc,mul_comm,mul_left_comm] using hB e he g hg hs P q r hP
    simp only [normalizedKernel,ite_eq_right hq,norm_mul,Real.norm_eq_abs,
      abs_of_nonneg (Analysis.Measure.muDensity_nonneg P r),abs_of_nonneg (Analysis.Measure.omega_nonneg r)]
    calc
      _ ≤ (C*Analysis.Measure.omega r)*Analysis.Measure.muDensity P r*Analysis.Measure.omega r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (Analysis.Measure.muDensity_nonneg P r)) (Analysis.Measure.omega_nonneg r)
      _ = _ := by unfold kernelDensity; ring

end WeakCoupling.WeightedEquation.Operator
