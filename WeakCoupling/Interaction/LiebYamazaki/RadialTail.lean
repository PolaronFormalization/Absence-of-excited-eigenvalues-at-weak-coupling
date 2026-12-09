module

public import WeakCoupling.Analysis.Measure.Powers
public import WeakCoupling.Interaction.FormFactor

/-!
# Form Factors

The radial majorant for the finite-cutoff Lieb–Yamazaki vectors. The exterior fourth-
power estimate supplies its L² bound.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

def radialTail (g L : ℝ) (k : Fock.Momentum) : ℂ :=
  if L < ‖k‖ then ((g / ‖k‖^2 : ℝ) : ℂ) else 0

theorem radialTail_measurable (g L : ℝ) : Measurable (radialTail g L) := by
  unfold radialTail
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div (measurable_norm.pow_const 2))) measurable_const

theorem radialTail_lintegral (g L : ℝ) :
    (∫⁻ k : Fock.Momentum, ENNReal.ofReal (‖radialTail g L k‖^2) ∂volume) =
      Interaction.Coefficients.coefficientDTailENN (g^2) L := by
  unfold Interaction.Coefficients.coefficientDTailENN
  rw [← lintegral_indicator (Interaction.Coefficients.highRegion_measurable L)]
  apply lintegral_congr
  intro k
  by_cases hk : L < ‖k‖
  · rw [Set.indicator_of_mem hk]
    simp only [radialTail, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Interaction.Coefficients.formFactor_sq (sq_nonneg g)]
    congr 1
    rw [div_pow, div_div, ← pow_add, ← pow_mul]
  · rw [Set.indicator_of_notMem hk]
    simp only [radialTail, ite_eq_right hk, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]

theorem radialTail_memLp (g L : ℝ) (hL : 0 < L) :
    MemLp (radialTail g L) 2 (volume : Measure Fock.Momentum) := by
  have hm : AEStronglyMeasurable (radialTail g L) (volume : Measure Fock.Momentum) :=
    (radialTail_measurable g L).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr
  rw [radialTail_lintegral]
  exact lt_top_iff_ne_top.mpr (Interaction.Coefficients.coefficientDTailENN_finite (g^2) L (sq_nonneg g) hL)

def radialTailL2 (g L : ℝ) (hL : 0 < L) : Fock.OneParticleSpace :=
  (radialTail_memLp g L hL).toLp _

theorem radialTailL2_ae (g L : ℝ) (hL : 0 < L) :
    radialTailL2 g L hL =ᵐ[volume] radialTail g L :=
  (radialTail_memLp g L hL).coeFn_toLp

theorem radialTailL2_norm_sq (g L : ℝ) (hL : 0 < L) :
    ‖radialTailL2 g L hL‖^2 ≤ 14 * Analysis.Measure.unitBallVolume * g^2 / L := by
  have hB : 0 ≤ 14 * Analysis.Measure.unitBallVolume * g^2 / L :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Analysis.Measure.unitBallVolume_pos.le)
      (sq_nonneg g)) hL.le
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (radialTailL2 g L hL)).integrable_norm_pow (p := 2) (by norm_num))
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  calc
    _ = ∫⁻ k : Fock.Momentum, ENNReal.ofReal (‖radialTail g L k‖^2) ∂volume :=
      lintegral_congr_ae ((radialTailL2_ae g L hL).mono (fun k hk =>
        congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hk))
    _ = Interaction.Coefficients.coefficientDTailENN (g^2) L := radialTail_lintegral g L
    _ ≤ _ := Interaction.Coefficients.coefficientDTailENN_bound (g^2) L (sq_nonneg g) hL

end WeakCoupling.Interaction.LiebYamazaki