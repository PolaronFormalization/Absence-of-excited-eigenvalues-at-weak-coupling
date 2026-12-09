module

public import WeakCoupling.Kernel.Construction.KernelMeasurability
public import WeakCoupling.Kernel.Construction.BoundsKernels
public import WeakCoupling.Energy.Translation
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrability of the translated kernel

The translated singular source factors admit an integrable product majorant on the zero-momentum one-particle energy domain. Consequently the translated kernel form is absolutely convergent.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem translatedSource_double_majorant_integrable (g : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace 0) (C : ℝ) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum => C *
      (‖(starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)‖ *
       ‖(starRingEnd ℂ) (Energy.oneParticleEmbedding 0 h x.2)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)‖))
      (volume.prod volume) :=
  (((Energy.translatedSourceLoad_integrable g P f).norm).mul_prod
    (Energy.translatedSourceLoad_integrable g P h).norm).const_mul C

theorem translatedThresholdKernelC_form_integrable (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2) (volume.prod volume) := by
  obtain ⟨C,hC,hBound⟩ := thresholdKernels_uniform_bound
  let T : Fock.Momentum × Fock.Momentum → Fock.Momentum × (Fock.Momentum × Fock.Momentum) := fun x => (P,x)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  have hCM := (thresholdKernelC_measurable e he g hg hs).comp hT
  have hCm : Measurable (fun x : Fock.Momentum × Fock.Momentum => thresholdKernelC e he g hg hs P x.1 x.2) := by
    simpa only [T,Function.comp_def] using hCM
  have hv : AEStronglyMeasurable (fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      ((Interaction.formFactor_measurable g).comp (measurable_id.add_const P))).aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2) (volume.prod volume) :=
    (((((Complex.conjCLE.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding 0 f))).comp_fst).mul hv.comp_fst).mul
        hCm.aestronglyMeasurable).mul hv.comp_snd).mul
          (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding 0 h)).comp_snd
  apply (translatedSource_double_majorant_integrable g P f h C).mono' hm
  exact Filter.Eventually.of_forall (fun x => by
    simp only [norm_mul,RCLike.norm_conj]
    have hc := (hBound g e he hg hs P x.1 x.2 hP).2.1
    calc
      _ = (‖Energy.oneParticleEmbedding 0 f x.1‖*‖(Froehlich.Signed.formFactor g (x.1+P) : ℂ)‖)*
          (‖Energy.oneParticleEmbedding 0 h x.2‖*‖(Froehlich.Signed.formFactor g (x.2+P) : ℂ)‖)*
            ‖thresholdKernelC e he g hg hs P x.1 x.2‖ := by ring
      _ ≤ (‖Energy.oneParticleEmbedding 0 f x.1‖*‖(Froehlich.Signed.formFactor g (x.1+P) : ℂ)‖)*
          (‖Energy.oneParticleEmbedding 0 h x.2‖*‖(Froehlich.Signed.formFactor g (x.2+P) : ℂ)‖)*C :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring)

end WeakCoupling.Kernel.Construction
