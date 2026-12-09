module

public import WeakCoupling.Kernel.Construction.FormUntranslated
public import WeakCoupling.Kernel.Construction.BoundsTranslation
public import WeakCoupling.Kernel.Construction.BoundsScalarTranslation

/-!
# The translated threshold kernel formula

The translated threshold form equals the translated kinetic and self-energy integral plus its absolutely convergent double kernel integral. The identity holds on the complete one-particle energy domain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem translatedThresholdForm_kernel_formula (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) volume ∧
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2) (volume.prod volume) ∧
    translatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      (∫ q : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) +
      ∫ x : Fock.Momentum × Fock.Momentum,
        (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
          thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
            Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume := by
  refine ⟨translatedThresholdFullDiagonal_integrable e he g hg hs f h,
    translatedThresholdKernelC_form_integrable e he g hg hs P hP f h,?_⟩
  unfold translatedThresholdForm
  rw [untranslatedThresholdForm_kernel_formula e he g hg hs hquarter heLower hquadratic P hP,
    thresholdScalar_translation_integral e he g hg hs P f h,
    thresholdKernelC_translation_integral e he g hg hs P hP f h]

end WeakCoupling.Kernel.Construction
