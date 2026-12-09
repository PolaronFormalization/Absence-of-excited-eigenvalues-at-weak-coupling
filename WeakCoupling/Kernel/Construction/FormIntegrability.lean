module

public import WeakCoupling.Energy.Source
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product majorants on the form domain

Weighted one-particle energy-domain inputs make the singular source-product majorant integrable. A bounded measurable kernel multiplied by those source factors therefore defines an absolutely convergent form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem formSource_product_norm_integrable (g : ℝ) (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) :
    Integrable (fun k => ‖Energy.oneParticleEmbedding P f k‖ *
      ‖(Froehlich.Signed.formFactor g k : ℂ)‖) volume := by
  have h := (Energy.weightedSource_pairing_integrable (Energy.oneParticleWeight P)
    (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P)
    (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (Energy.source_quotient_memLp g P) f).norm
  simpa only [Energy.oneParticleEmbedding,norm_mul,Complex.star_def,Complex.norm_conj] using h

theorem formSource_double_majorant_integrable (g : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace P) (C : ℝ) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      C * ((‖Energy.oneParticleEmbedding P f x.1‖ * ‖(Froehlich.Signed.formFactor g x.1 : ℂ)‖) *
        (‖Energy.oneParticleEmbedding P h x.2‖ * ‖(Froehlich.Signed.formFactor g x.2 : ℂ)‖)))
      (volume.prod volume) :=
  ((formSource_product_norm_integrable g P f).mul_prod
    (formSource_product_norm_integrable g P h)).const_mul C

theorem formSource_bounded_kernel_integrable (g : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace P) (J : Fock.Momentum × Fock.Momentum → ℂ) (C : ℝ)
    (hJ : ∀ x, ‖J x‖ ≤ C)
    (hmeas : AEStronglyMeasurable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
        J x * (Froehlich.Signed.formFactor g x.2 : ℂ) * Energy.oneParticleEmbedding P h x.2)
      (volume.prod volume)) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
        J x * (Froehlich.Signed.formFactor g x.2 : ℂ) * Energy.oneParticleEmbedding P h x.2)
      (volume.prod volume) := by
  apply (formSource_double_majorant_integrable g P f h C).mono' hmeas
  exact Filter.Eventually.of_forall fun x => by
    simp only [norm_mul,Complex.norm_conj]
    calc
      _ = ((‖Energy.oneParticleEmbedding P f x.1‖ * ‖(Froehlich.Signed.formFactor g x.1 : ℂ)‖) *
          (‖Energy.oneParticleEmbedding P h x.2‖ * ‖(Froehlich.Signed.formFactor g x.2 : ℂ)‖)) * ‖J x‖ := by ring
      _ ≤ ((‖Energy.oneParticleEmbedding P f x.1‖ * ‖(Froehlich.Signed.formFactor g x.1 : ℂ)‖) *
          (‖Energy.oneParticleEmbedding P h x.2‖ * ‖(Froehlich.Signed.formFactor g x.2 : ℂ)‖)) * C :=
        mul_le_mul_of_nonneg_left (hJ x) (by positivity)
      _ = _ := by ring

end WeakCoupling.Kernel.Construction
