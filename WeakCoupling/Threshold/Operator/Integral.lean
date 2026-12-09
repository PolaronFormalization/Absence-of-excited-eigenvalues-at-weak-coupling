module

public import WeakCoupling.Threshold.Operator.Majorant

/-!
# Kernel Construction

The dominated threshold kernel defines a bounded operator on the one-particle space. Its
source coefficient defines an L² vector, with uniform norm bounds.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Threshold.Operator

def kernelBound : ℝ := kernel_product_majorant.choose

theorem kernelBound_positive : 0 < kernelBound :=
  kernel_product_majorant.choose_spec.1

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

include hP in
theorem kernelBound_bound (q r : Fock.Momentum) :
    ‖kernel e he g hg hs P q r‖ ≤
      kernelBound*kernelMajorant P q*kernelMajorant P r :=
  kernel_product_majorant.choose_spec.2 e he g hg hs P q r hP

def integralOperator : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
  Analysis.IntegralOperator.kernelIntegralOperator (kernelMajorant P) (kernelMajorant_memLp P hP)
    (kernelMajorant_nonnegative P) (kernel e he g hg hs P)
    (kernel_measurable e he g hg hs P) kernelBound
    kernelBound_positive.le (kernelBound_bound e he g hg hs P hP)

theorem integralOperator_ae (f : Fock.OneParticleSpace) :
    integralOperator e he g hg hs P hP f =ᵐ[volume]
      (fun q => ∫ r, kernel e he g hg hs P q r*f r) :=
  Analysis.IntegralOperator.kernelIntegralOperator_ae (kernelMajorant P) (kernelMajorant_memLp P hP)
    (kernelMajorant_nonnegative P) (kernel e he g hg hs P)
    (kernel_measurable e he g hg hs P) kernelBound
    kernelBound_positive.le (kernelBound_bound e he g hg hs P hP) f

include hP in
theorem sourceCoefficient_memLp : MemLp (sourceCoefficient e he g hg hs P) 2 volume := by
  obtain ⟨C,hC,hB⟩ := sourceCoefficient_majorant
  apply ((kernelMajorant_memLp P hP).const_mul (C*|g|)).mono'
    (sourceCoefficient_measurable e he g hg hs P).aestronglyMeasurable
  exact Eventually.of_forall (fun q => hB e he g hg hs P q hP)

def sourceVector : Fock.OneParticleSpace :=
  (sourceCoefficient_memLp e he g hg hs P hP).toLp (sourceCoefficient e he g hg hs P)

theorem sourceVector_ae : sourceVector e he g hg hs P hP =ᵐ[volume]
    sourceCoefficient e he g hg hs P := MemLp.coeFn_toLp _

theorem integralOperator_norm_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖integralOperator e he g hg hs P hP‖ ≤ C := by
  obtain ⟨CI,hCI,hB⟩ := kernelMajorant_squaredNorm_uniform
  refine ⟨kernelBound*CI,mul_pos kernelBound_positive hCI,?_⟩
  intro e he g hg hs P hP
  exact (Analysis.IntegralOperator.kernelIntegralOperator_norm_le (kernelMajorant P) (kernelMajorant_memLp P hP)
    (kernelMajorant_nonnegative P) (kernel e he g hg hs P)
    (kernel_measurable e he g hg hs P) kernelBound
    kernelBound_positive.le (kernelBound_bound e he g hg hs P hP)).trans
      (mul_le_mul_of_nonneg_left (hB P hP) kernelBound_positive.le)

theorem sourceVector_norm_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖sourceVector e he g hg hs P hP‖ ≤ C*|g| := by
  obtain ⟨CB,hCB,hB⟩ := sourceCoefficient_majorant
  obtain ⟨CI,hCI,hI⟩ := kernelMajorant_squaredNorm_uniform
  refine ⟨CB*(CI+1),by positivity,?_⟩
  intro e he g hg hs P hP
  let a := (kernelMajorant_memLp P hP).toLp (kernelMajorant P)
  have ha : ‖a‖ ≤ CI+1 := by
    have hi := hI P hP
    have hn := norm_nonneg a
    change ‖a‖^2 ≤ CI at hi
    nlinarith
  have hb : ‖sourceVector e he g hg hs P hP‖ ≤ (CB*|g|)*‖a‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [sourceVector_ae e he g hg hs P hP,
      MemLp.coeFn_toLp (kernelMajorant_memLp P hP)] with q hq haq
    rw [hq,haq,Real.norm_eq_abs,abs_of_nonneg (kernelMajorant_nonnegative P q)]
    exact hB e he g hg hs P q hP
  exact hb.trans ((mul_le_mul_of_nonneg_left ha (mul_nonneg hCB.le (abs_nonneg g))).trans_eq (by ring))

end WeakCoupling.Threshold.Operator
