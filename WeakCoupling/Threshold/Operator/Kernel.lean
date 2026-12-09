module

public import WeakCoupling.Kernel.Cancellation.Bounds
public import WeakCoupling.Kernel.Construction.KernelMeasurability

/-!
# Kernel Symbols

The weighted kernel, source coefficient and common majorant are measurable. Product
bounds provide the estimates needed for their operator realizations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.Threshold.Operator

def kernelMajorant (P q : Fock.Momentum) : ℝ := Analysis.Measure.omega q*Analysis.Measure.wDensity P q

def kernel (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q r : Fock.Momentum) : ℂ :=
  (Analysis.Measure.wDensity P q : ℂ)*(Kernel.Regularity.remainderKernel e he g hg hs P q r : ℂ)*(Analysis.Measure.wDensity P r : ℂ)

def sourceCoefficient (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q : Fock.Momentum) : ℂ :=
  (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)

theorem kernelMajorant_nonnegative (P q : Fock.Momentum) : 0 ≤ kernelMajorant P q :=
  mul_nonneg (Analysis.Measure.omega_nonneg q) (Analysis.Measure.wDensity_nonneg P q)

theorem kernelMajorant_measurable (P : Fock.Momentum) : Measurable (kernelMajorant P) :=
  Analysis.Measure.omega_measurable.mul (Analysis.Measure.wDensity_measurable P)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

private theorem realKernel_measurable (P : Fock.Momentum) :
    Measurable (fun qr : Fock.Momentum × Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P qr.1 qr.2).re) := by
  have hm : Measurable (fun qr : Fock.Momentum × Fock.Momentum => (P,qr)) :=
    (measurable_const : Measurable (fun _ : Fock.Momentum × Fock.Momentum => P)).prodMk measurable_id
  have h := (Kernel.Construction.thresholdKernelC_measurable e he g hg hs).comp hm
  have hc : Measurable (fun qr : Fock.Momentum × Fock.Momentum => Kernel.Construction.thresholdKernelC e he g hg hs P qr.1 qr.2) := by
    simpa only [Function.comp_def] using! h
  exact Complex.continuous_re.measurable.comp hc

theorem kernelPsi_measurable (P : Fock.Momentum) : Measurable (Kernel.Regularity.psi e he g hg hs P) := by
  have h := (realKernel_measurable e he g hg hs P).comp
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : Fock.Momentum => (0 : Fock.Momentum))))
  have hc : Measurable (fun q : Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P q 0).re) := by
    simpa only [Function.comp_def] using! h
  exact hc.sub measurable_const

theorem remainderKernel_measurable (P : Fock.Momentum) :
    Measurable (Function.uncurry (Kernel.Regularity.remainderKernel e he g hg hs P)) := by
  have hC := realKernel_measurable e he g hg hs P
  have hq := hC.comp (measurable_fst.prodMk (measurable_const : Measurable (fun _ : Fock.Momentum × Fock.Momentum => (0 : Fock.Momentum))))
  have hr := hC.comp ((measurable_const : Measurable (fun _ : Fock.Momentum × Fock.Momentum => (0 : Fock.Momentum))).prodMk measurable_snd)
  have h := ((hC.sub hq).sub hr).add (measurable_const : Measurable (fun _ : Fock.Momentum × Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re))
  have hf : Function.uncurry (Kernel.Regularity.remainderKernel e he g hg hs P) =
      (fun qr : Fock.Momentum × Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P qr.1 qr.2).re-
        (Kernel.Construction.thresholdKernelC e he g hg hs P qr.1 0).re-(Kernel.Construction.thresholdKernelC e he g hg hs P 0 qr.2).re+
        (Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re) := by
    funext qr
    exact Kernel.Cancellation.remainderKernel_double_difference e he g hg hs P qr.1 qr.2
  rw [hf]
  simpa only [Function.comp_def] using! h

theorem kernel_measurable (P : Fock.Momentum) : Measurable (Function.uncurry (kernel e he g hg hs P)) := by
  have hw := Complex.continuous_ofReal.measurable.comp (Analysis.Measure.wDensity_measurable P)
  exact ((hw.comp measurable_fst).mul
    (Complex.continuous_ofReal.measurable.comp (remainderKernel_measurable e he g hg hs P))).mul (hw.comp measurable_snd)

theorem sourceCoefficient_measurable (P : Fock.Momentum) : Measurable (sourceCoefficient e he g hg hs P) :=
  ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp (Analysis.Measure.wDensity_measurable P))).mul
    (Complex.continuous_ofReal.measurable.comp (kernelPsi_measurable e he g hg hs P)))

theorem kernel_product_majorant : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q r : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖kernel e he g hg hs P q r‖ ≤ C*kernelMajorant P q*kernelMajorant P r := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.remainderKernel_uniform_bound
  refine ⟨C,hC,?_⟩
  intro e he g hg hs P q r hP
  simp only [kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Analysis.Measure.wDensity_nonneg P q),abs_of_nonneg (Analysis.Measure.wDensity_nonneg P r)]
  calc
    _ ≤ Analysis.Measure.wDensity P q*(C*Analysis.Measure.omega q*Analysis.Measure.omega r)*Analysis.Measure.wDensity P r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB e he g hg hs P q r hP)
        (Analysis.Measure.wDensity_nonneg P q)) (Analysis.Measure.wDensity_nonneg P r)
    _ = _ := by unfold kernelMajorant; ring

end WeakCoupling.Threshold.Operator
