module

public import WeakCoupling.Kernel.Construction.FormThreshold
public import WeakCoupling.Kernel.Construction.FormSingularKernel
public import WeakCoupling.Kernel.Construction.FormVacuumProduct
public import WeakCoupling.Kernel.Construction.BoundsFullDiagonal
public import Mathlib.Tactic.LinearCombination

/-!
# The untranslated threshold kernel formula

The vacuum source contribution and the singular high-sector correction combine to give the scalar kernel C = d⁻¹ − J in the one-particle threshold form.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem vacuum_sub_kernelJ_integral (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (f h : Energy.OneParticleSpace P) :
    (((1+e-‖P‖^2)⁻¹ : ℝ) : ℂ)*⟪f,Feshbach.sourceOperator g P h⟫_ℂ -
      (∫ x : Fock.Momentum × Fock.Momentum, thresholdJProduct e he g hg hs P f h x ∂volume.prod volume) =
    ∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ)*
        thresholdKernelC e he g hg hs P (x.1-P) (x.2-P)*(Froehlich.Signed.formFactor g x.2 : ℂ)*
          Energy.oneParticleEmbedding P h x.2 ∂volume.prod volume := by
  let c : ℂ := (((1+e-‖P‖^2)⁻¹ : ℝ) : ℂ)
  have hV := onePhononSourceOperator_product_integral g P f h
  have hJ := thresholdKernelJ_form_integrable e he g hg hs P hP f h
  simp only [thresholdJProduct]
  rw [hV.2,←integral_const_mul,←integral_sub (hV.1.const_mul c) hJ]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only [thresholdKernelC,c]
    ring

theorem untranslatedThresholdForm_kernel_formula (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace P) :
    untranslatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      (∫ k : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*
        ((‖k-P‖^2+Resolvent.Auxiliary.selfEnergy e (k-P) he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding P h k) +
      ∫ x : Fock.Momentum × Fock.Momentum,
        (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ)*
          thresholdKernelC e he g hg hs P (x.1-P) (x.2-P)*(Froehlich.Signed.formFactor g x.2 : ℂ)*
            Energy.oneParticleEmbedding P h x.2 ∂volume.prod volume := by
  have hFull := (thresholdFullDiagonal_integrable_and_combine e he g hg hs P f h).2
  have hC := vacuum_sub_kernelJ_integral e he g hg hs P hP f h
  rw [untranslatedThresholdForm_components,
    (oneParticle_threshold_free_integral e P f h).2,
    thresholdCorrection_kernel_formula e he g hg hs P hP hquarter heLower hquadratic f h]
  linear_combination hFull+hC

end WeakCoupling.Kernel.Construction
