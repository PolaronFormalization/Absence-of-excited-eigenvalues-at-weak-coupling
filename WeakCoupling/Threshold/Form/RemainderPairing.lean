module

public import WeakCoupling.Threshold.Form.RadialCancellation
public import WeakCoupling.Threshold.Operator.KernelSymmetries

/-!
# Remainder Form

The remainder kernel integral equals the pairing of radial images with the bounded
integral operator.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

theorem radialWeightedSource_factor (g : ℝ) (P q : Fock.Momentum) (hq : q ≠ 0) :
    (g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ) = (Froehlich.Signed.formFactor g (q+P) : ℂ) := by
  simpa only [Analysis.Measure.thresholdSource,map_mul,Complex.conj_ofReal,mul_one] using
    source_radial_pairing g P q hq (1 : ℂ)

private theorem remainder_scalar (g : ℝ) (P q r : Fock.Momentum) (hq : q ≠ 0) (hr : r ≠ 0)
    (a : ℝ) (z w : ℂ) :
    ((g^2 : ℝ) : ℂ)*((starRingEnd ℂ) ((‖q‖ : ℂ)*z)*
      (((Analysis.Measure.wDensity P q : ℂ)*(a : ℂ)*(Analysis.Measure.wDensity P r : ℂ))*((‖r‖ : ℂ)*w))) =
    (starRingEnd ℂ) z*(Froehlich.Signed.formFactor g (q+P) : ℂ)*(a : ℂ)*(Froehlich.Signed.formFactor g (r+P) : ℂ)*w := by
  calc
    _ = (starRingEnd ℂ) z*((g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ))*(a : ℂ)*
        ((g : ℂ)*(Analysis.Measure.wDensity P r : ℂ)*(‖r‖ : ℂ))*w := by
      simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
      ring
    _ = _ := by rw [radialWeightedSource_factor g P q hq,radialWeightedSource_factor g P r hr]

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

theorem radialRemainder_inner_integral (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.remainderKernel e he g hg hs P x.1 x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
          Energy.oneParticleEmbedding 0 h x.2) (volume.prod volume) ∧
    ((g^2 : ℝ) : ℂ)*⟪radialMap f,Threshold.Operator.integralOperator e he g hg hs P hP (radialMap h)⟫_ℂ =
      ∫ x : Fock.Momentum × Fock.Momentum,
        (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
          (Kernel.Regularity.remainderKernel e he g hg hs P x.1 x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
            Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume := by
  let a := Threshold.Operator.kernelMajorant P
  let ha := Threshold.Operator.kernelMajorant_memLp P hP
  let k := Threshold.Operator.kernel e he g hg hs P
  let hk := Threshold.Operator.kernel_measurable e he g hg hs P
  let M := Threshold.Operator.kernelBound
  let hb := Threshold.Operator.kernelBound_bound e he g hg hs P hP
  let uf := radialMap f
  let uh := radialMap h
  have hi := (Analysis.IntegralOperator.kernelPairing_integrable a ha k hk M hb uf uh).const_mul ((g^2 : ℝ) : ℂ)
  have hF := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae (radialMap_ae f)
  have hH := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae (radialMap_ae h)
  have hQ := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae ((volume : Measure Fock.Momentum).ae_ne 0)
  have hR := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Fock.Momentum))
    (ν := (volume : Measure Fock.Momentum))).ae ((volume : Measure Fock.Momentum).ae_ne 0)
  have hp : (fun x : Fock.Momentum × Fock.Momentum => ((g^2 : ℝ) : ℂ)*((starRingEnd ℂ) (uf x.1)*(k x.1 x.2*uh x.2))) =ᵐ[volume.prod volume]
      (fun x : Fock.Momentum × Fock.Momentum =>
        (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
          (Kernel.Regularity.remainderKernel e he g hg hs P x.1 x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*
            Energy.oneParticleEmbedding 0 h x.2) := by
    filter_upwards [hF,hH,hQ,hR] with x hf hh hq hr
    change ((g^2 : ℝ) : ℂ)*((starRingEnd ℂ) (radialMap f x.1)*
      (Threshold.Operator.kernel e he g hg hs P x.1 x.2*radialMap h x.2)) = _
    rw [hf,hh]
    exact remainder_scalar g P x.1 x.2 hq hr (Kernel.Regularity.remainderKernel e he g hg hs P x.1 x.2)
      (Energy.oneParticleEmbedding 0 f x.1) (Energy.oneParticleEmbedding 0 h x.2)
  have hInner : ⟪uf,Threshold.Operator.integralOperator e he g hg hs P hP uh⟫_ℂ =
      ∫ x : Fock.Momentum × Fock.Momentum,(starRingEnd ℂ) (uf x.1)*(k x.1 x.2*uh x.2) ∂volume.prod volume :=
    Analysis.IntegralOperator.kernelIntegralOperator_inner a ha k hk M hb (Threshold.Operator.kernelMajorant_nonnegative P)
      Threshold.Operator.kernelBound_positive.le uf uh
  refine ⟨hi.congr hp,?_⟩
  rw [hInner]
  exact (integral_const_mul _ _).symm.trans (integral_congr_ae hp)

end WeakCoupling.Threshold.Form
