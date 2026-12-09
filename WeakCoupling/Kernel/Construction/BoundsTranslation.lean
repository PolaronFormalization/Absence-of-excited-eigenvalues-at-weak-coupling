module

public import WeakCoupling.Kernel.Construction.BoundsTranslatedIntegrability
public import WeakCoupling.Kernel.Construction.FormKernelIntegrability

/-!
# Translating the kernel form

Changing both integration variables translates the kernel form to the fixed zero-momentum one-particle energy space. Absolute integrability justifies the product change of variables.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

private theorem translated_embedding_ae (P : Fock.Momentum) (f : Energy.OneParticleSpace 0) :
    (fun q => Energy.oneParticleEmbedding P ((Energy.translation P).symm f) (q+P)) =ᵐ[volume]
      (fun q => Energy.oneParticleEmbedding 0 f q) := by
  rw [Energy.translation_symm_intertwines,Energy.momentumTranslation_symm_apply]
  have h := (Analysis.Measure.space_translation_preserving P).quasiMeasurePreserving.ae
    (Analysis.translation_ae P (Energy.oneParticleEmbedding 0 f))
  filter_upwards [h] with q hq
  simpa only [add_sub_cancel_right] using hq

theorem thresholdKernelC_translation_integral (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (_hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace 0) :
    (∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P ((Energy.translation P).symm f) x.1)*
        (Froehlich.Signed.formFactor g x.1 : ℂ)*thresholdKernelC e he g hg hs P (x.1-P) (x.2-P)*
          (Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P ((Energy.translation P).symm h) x.2
      ∂(volume.prod volume)) =
    ∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2 ∂(volume.prod volume) := by
  let G := fun x : Fock.Momentum × Fock.Momentum =>
    (starRingEnd ℂ) (Energy.oneParticleEmbedding P ((Energy.translation P).symm f) x.1)*
      (Froehlich.Signed.formFactor g x.1 : ℂ)*thresholdKernelC e he g hg hs P (x.1-P) (x.2-P)*
        (Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P ((Energy.translation P).symm h) x.2
  let T := Prod.map (fun q : Fock.Momentum => q+P) (fun r : Fock.Momentum => r+P)
  have hm : MeasurePreserving T (volume.prod volume) (volume.prod volume) :=
    (Analysis.Measure.space_translation_preserving P).prod (Analysis.Measure.space_translation_preserving P)
  have hemb : MeasurableEmbedding T :=
    (MeasurableEquiv.addRight P).measurableEmbedding.prodMap (MeasurableEquiv.addRight P).measurableEmbedding
  have hF := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae (translated_embedding_ae P f)
  have hH := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae (translated_embedding_ae P h)
  calc
    _ = ∫ x : Fock.Momentum × Fock.Momentum, G (T x) ∂(volume.prod volume) :=
      (hm.integral_comp hemb G).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF,hH] with x hf hh
      simp only [G,T,Prod.map,add_sub_cancel_right]
      rw [hf,hh]

end WeakCoupling.Kernel.Construction
