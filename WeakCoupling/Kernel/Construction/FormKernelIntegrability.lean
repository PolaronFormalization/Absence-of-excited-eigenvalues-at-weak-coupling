module

public import WeakCoupling.Kernel.Construction.FormIntegrability
public import WeakCoupling.Kernel.Construction.KernelMeasurability
public import WeakCoupling.Kernel.Construction.BoundsKernels

/-!
# Absolute integrability of the kernel forms

Joint measurability and uniform scalar bounds establish product integrability of the singular and cutoff kernels on the one-particle energy domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

private theorem form_kernel_measurable (g : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace P) (J : Fock.Momentum × Fock.Momentum → ℂ) (hJ : Measurable J) :
    AEStronglyMeasurable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
        J x * (Froehlich.Signed.formFactor g x.2 : ℂ) * Energy.oneParticleEmbedding P h x.2)
      (volume.prod volume) := by
  have hv : AEStronglyMeasurable (fun k : Fock.Momentum => (Froehlich.Signed.formFactor g k : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (Interaction.formFactor_measurable g)).aestronglyMeasurable
  exact (((((Complex.conjCLE.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding P f))).comp_fst).mul hv.comp_fst).mul
      hJ.aestronglyMeasurable).mul hv.comp_snd).mul
        (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding P h)).comp_snd

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

include hP in
theorem thresholdKernelJ_form_integrable (f h : Energy.OneParticleSpace P) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
        thresholdKernelJ e he g hg hs P (x.1-P) (x.2-P) * (Froehlich.Signed.formFactor g x.2 : ℂ) *
          Energy.oneParticleEmbedding P h x.2) (volume.prod volume) := by
  obtain ⟨C,hC,hBound⟩ := thresholdKernels_uniform_bound
  let J := fun x : Fock.Momentum × Fock.Momentum => thresholdKernelJ e he g hg hs P (x.1-P) (x.2-P)
  have ht : Continuous (fun x : Fock.Momentum × Fock.Momentum => (P,(x.1-P,x.2-P))) := by fun_prop
  have hJ : Measurable J := ((thresholdKernelJ_continuous e he g hg hs).comp ht).measurable
  exact formSource_bounded_kernel_integrable g P f h J C
    (fun x => (hBound g e he hg hs P (x.1-P) (x.2-P) hP).1)
    (form_kernel_measurable g P f h J hJ)

include hP in
theorem thresholdKernelC_form_integrable (f h : Energy.OneParticleSpace P) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
        thresholdKernelC e he g hg hs P (x.1-P) (x.2-P) * (Froehlich.Signed.formFactor g x.2 : ℂ) *
          Energy.oneParticleEmbedding P h x.2) (volume.prod volume) := by
  obtain ⟨C,hC,hBound⟩ := thresholdKernels_uniform_bound
  let J := fun x : Fock.Momentum × Fock.Momentum => thresholdKernelC e he g hg hs P (x.1-P) (x.2-P)
  have ht : Continuous (fun x : Fock.Momentum × Fock.Momentum => (P,(x.1-P,x.2-P))) := by fun_prop
  have hComposed := (thresholdKernelC_measurable e he g hg hs).comp ht.measurable
  have hJ : Measurable J := by
    simpa only [Function.comp_def,J] using hComposed
  have hb : ∀ x : Fock.Momentum × Fock.Momentum, ‖J x‖ ≤ C :=
    fun x => (hBound g e he hg hs P (x.1-P) (x.2-P) hP).2.1
  have hm := form_kernel_measurable g P f h J hJ
  have hI := formSource_bounded_kernel_integrable g P f h J C hb hm
  simpa only [J] using hI

include hP in
theorem cutoffThresholdKernelJ_form_integrable (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ) *
        cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ) *
          Energy.oneParticleEmbedding P h x.2) (volume.prod volume) := by
  obtain ⟨C,hC,hBound⟩ := thresholdKernels_uniform_bound
  let J := fun x : Fock.Momentum × Fock.Momentum => cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P)
  have ht : Continuous (fun x : Fock.Momentum × Fock.Momentum => (P,(x.1-P,x.2-P))) := by fun_prop
  have hJ : Measurable J := ((cutoffThresholdKernelJ_continuous e he g hg hs Λ).comp ht).measurable
  let b := fun k : Fock.Momentum => if ‖k‖ ≤ Λ.val then (1 : ℂ) else 0
  have hb : Measurable b := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    measurable_const measurable_const
  let K := fun x : Fock.Momentum × Fock.Momentum => b x.1 * J x * b x.2
  have hK : Measurable K := ((hb.comp measurable_fst).mul hJ).mul (hb.comp measurable_snd)
  have hKC (x : Fock.Momentum × Fock.Momentum) : ‖K x‖ ≤ C := by
    by_cases h1 : ‖x.1‖ ≤ Λ.val
    · by_cases h2 : ‖x.2‖ ≤ Λ.val
      · simpa only [K,b,ite_eq_left h1,ite_eq_left h2,one_mul,mul_one] using
          ((hBound g e he hg hs P (x.1-P) (x.2-P) hP).2.2 Λ).1
      · simpa only [K,b,ite_eq_left h1,ite_eq_right h2,mul_zero,norm_zero] using hC.le
    · simp only [K,b,ite_eq_right h1,zero_mul,norm_zero]
      exact hC.le
  have hbase := formSource_bounded_kernel_integrable g P f h K C hKC
    (form_kernel_measurable g P f h K hK)
  have hmask (k : Fock.Momentum) : (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) = (Froehlich.Signed.formFactor g k : ℂ) * b k := by
    by_cases hk : ‖k‖ ≤ Λ.val <;> simp only [Froehlich.Signed.cutoffFormFactor,b,hk,ite_true,ite_false,mul_one,mul_zero,Complex.ofReal_zero]
  apply hbase.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [hmask,hmask]
    dsimp only [K]
    ring

end WeakCoupling.Kernel.Construction
