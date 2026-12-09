module

public import WeakCoupling.Threshold.Form.RadialMap
public import WeakCoupling.Threshold.Operator.Kernel
public import Mathlib.Tactic.LinearCombination

/-!
# Radial Cancellation

The radial weight cancels the infrared denominator away from the origin. At nonzero
total momentum the translated source is represented by an L² vector.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

theorem wDensity_radial_cancel (P q : Fock.Momentum) (hq : q ≠ 0) :
    Analysis.Measure.wDensity P q*‖q‖ = ‖q+P‖⁻¹ := by
  have hn : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  unfold Analysis.Measure.wDensity
  rw [one_div,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hn,mul_one]

theorem wDensity_radial_cancel_complex (P q : Fock.Momentum) (hq : q ≠ 0) :
    (Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ) = ((‖q+P‖⁻¹ : ℝ) : ℂ) := by
  rw [←Complex.ofReal_mul,wDensity_radial_cancel P q hq]

theorem source_radial_pairing (g : ℝ) (P q : Fock.Momentum) (hq : q ≠ 0) (z : ℂ) :
    (starRingEnd ℂ) (Analysis.Measure.thresholdSource g P q)*((‖q‖ : ℂ)*z) = (Froehlich.Signed.formFactor g (q+P) : ℂ)*z := by
  simp only [Analysis.Measure.thresholdSource,map_mul,Complex.conj_ofReal]
  calc
    _ = (g : ℂ)*((Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ))*z := by ring
    _ = _ := by
      rw [wDensity_radial_cancel_complex P q hq]
      simp only [Froehlich.Signed.formFactor,Complex.ofReal_inv,Complex.ofReal_mul,div_eq_mul_inv]

def translatedHilbertSource (g : ℝ) (P : Fock.Momentum) (hP : P ≠ 0) : Fock.OneParticleSpace :=
  (Analysis.Measure.thresholdSource_memLp g P hP).toLp (Analysis.Measure.thresholdSource g P)

theorem translatedHilbertSource_ae (g : ℝ) (P : Fock.Momentum) (hP : P ≠ 0) :
    translatedHilbertSource g P hP =ᵐ[volume] Analysis.Measure.thresholdSource g P := MemLp.coeFn_toLp _

/-- All energy-space inputs are allowed. The L2 source is asserted ONLY
at nonzero P, and the sole radial cancellation excludes the null point q=0. -/
theorem translatedLinearSource_eq_hilbert_radial (g : ℝ) (P : Fock.Momentum) (hP : P ≠ 0)
    (f : Energy.OneParticleSpace 0) :
    Energy.translatedLinearSource g P f = ⟪translatedHilbertSource g P hP,radialMap f⟫_ℂ := by
  rw [Energy.translatedLinearSource_integral,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [translatedHilbertSource_ae g P hP,radialMap_ae f,
    (volume : Measure Fock.Momentum).ae_ne 0] with q ht hu hq
  rw [ht,hu,RCLike.inner_apply']
  have h := source_radial_pairing g P q hq (Energy.oneParticleEmbedding 0 f q)
  linear_combination -h

end WeakCoupling.Threshold.Form
