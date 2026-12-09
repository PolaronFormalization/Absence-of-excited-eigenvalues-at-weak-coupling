module

public import MathPhys.QFT.Fock.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrable kernel rows

A measurable kernel dominated by M a(q) a(r), with a in L², has absolutely integrable rows against each L² vector. The row integrals are measurable and satisfy the Cauchy–Schwarz majorant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Analysis.IntegralOperator

def kernelRowIntegral (k : Fock.Momentum → Fock.Momentum → ℂ) (f : Fock.OneParticleSpace) (q : Fock.Momentum) : ℂ :=
  ∫ r, k q r*f r

theorem kernelMajorant_product_integrable (a : Fock.Momentum → ℝ)
    (ha : MemLp a 2 volume) (f : Fock.OneParticleSpace) :
    Integrable (fun r => a r*‖f r‖) := by
  simpa only [Pi.mul_apply] using! ha.integrable_mul (Lp.memLp f).norm

theorem kernelMajorant_cauchy (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume)
    (f : Fock.OneParticleSpace) : ∫ r, a r*‖f r‖ ≤ ‖ha.toLp a‖*‖f‖ := by
  let hN := (Lp.memLp f).norm
  let A : Lp ℝ 2 (volume : Measure Fock.Momentum) := ha.toLp a
  let B : Lp ℝ 2 (volume : Measure Fock.Momentum) := hN.toLp (fun r => ‖f r‖)
  have hBN : ‖B‖ = (eLpNorm (fun r => ‖f r‖) 2 volume).toReal := by
    simpa only [B] using! Lp.norm_toLp (fun r => ‖f r‖) hN
  have hB : ‖B‖ = ‖f‖ := by
    refine hBN.trans ?_
    have hn : eLpNorm (fun r : Fock.Momentum => ‖f r‖) 2 volume =
        eLpNorm (fun r : Fock.Momentum => f r) 2 volume :=
      eLpNorm_norm (fun r : Fock.Momentum => f r) (Lp.aestronglyMeasurable f)
    exact (congrArg ENNReal.toReal hn).trans (Lp.norm_def f).symm
  have hEq : (∫ r, a r*‖f r‖) = ⟪A,B⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp ha,MemLp.coeFn_toLp hN] with r hr hn
    simp only [A,B,Real.inner_apply,hr,hn]
  calc
    _ = ⟪A,B⟫_ℝ := hEq
    _ ≤ ‖⟪A,B⟫_ℝ‖ := le_abs_self _
    _ ≤ ‖A‖*‖B‖ := norm_inner_le_norm A B
    _ = _ := by rw [hB]

theorem kernelRowIntegral_aestronglyMeasurable (k : Fock.Momentum → Fock.Momentum → ℂ)
    (hk : Measurable (Function.uncurry k)) (f : Fock.OneParticleSpace) :
    AEStronglyMeasurable (kernelRowIntegral k f) volume := by
  have h : AEStronglyMeasurable (fun z : Fock.Momentum × Fock.Momentum => k z.1 z.2*f z.2)
      ((volume : Measure Fock.Momentum).prod volume) :=
    hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd
  exact h.integral_prod_right'

theorem kernelRow_integrable (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume)
    (k : Fock.Momentum → Fock.Momentum → ℂ) (hk : Measurable (Function.uncurry k)) (M : ℝ)
    (hbound : ∀ q r, ‖k q r‖ ≤ M*a q*a r) (f : Fock.OneParticleSpace) (q : Fock.Momentum) :
    Integrable (fun r => k q r*f r) := by
  have hmajor : Integrable (fun r => (M*a q)*(a r*‖f r‖)) :=
    (kernelMajorant_product_integrable a ha f).const_mul _
  have hmeas : AEStronglyMeasurable (fun r => k q r*f r) volume :=
    (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  apply hmajor.mono' hmeas
  exact Filter.Eventually.of_forall (fun r => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbound q r) (norm_nonneg (f r))).trans_eq (by ring))

theorem kernelRowIntegral_norm_le (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume)
    (k : Fock.Momentum → Fock.Momentum → ℂ) (hk : Measurable (Function.uncurry k)) (M : ℝ)
    (hbound : ∀ q r, ‖k q r‖ ≤ M*a q*a r) (f : Fock.OneParticleSpace) (q : Fock.Momentum) :
    ‖kernelRowIntegral k f q‖ ≤ (M*a q)*(∫ r, a r*‖f r‖) := by
  have hrow := kernelRow_integrable a ha k hk M hbound f q
  have hmajor := (kernelMajorant_product_integrable a ha f).const_mul (M*a q)
  have hnorm (r : Fock.Momentum) : ‖k q r*f r‖ ≤ (M*a q)*(a r*‖f r‖) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hbound q r) (norm_nonneg (f r))).trans_eq (by ring)
  calc
    _ ≤ ∫ r, ‖k q r*f r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r, (M*a q)*(a r*‖f r‖) := integral_mono hrow.norm hmajor hnorm
    _ = _ := integral_const_mul _ _

end WeakCoupling.Analysis.IntegralOperator
