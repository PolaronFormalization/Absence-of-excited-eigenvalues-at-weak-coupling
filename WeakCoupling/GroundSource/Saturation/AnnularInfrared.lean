module

public import WeakCoupling.GroundSource.Saturation.AnnularTest
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Annular tests of the infrared coefficient

Truncating the infrared function to an annulus gives an L² test vector. This isolates
its singular coefficient while preserving the weak source identity.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace WeakCoupling.GroundSource.Saturation

/-- The infrared function is truncated only for an annular L2 test. -/
def annularInfraredRow (g M : ℝ) : Fock.Momentum → ℂ :=
  (annulus M).indicator (fun q => ((g/‖q‖^2 : ℝ) : ℂ))

theorem annulus_measurable (M : ℝ) : MeasurableSet (annulus M) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

theorem annularInfraredRow_memLp (g M : ℝ) (hM : 1 ≤ M) :
    MemLp (annularInfraredRow g M) 2 volume := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hfinite : volume (annulus M) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (measure_mono (show annulus M ⊆ Metric.closedBall 0 M from
      fun q hq => by simpa only [Metric.mem_closedBall,dist_zero_right] using hq.2))
    exact measure_closedBall_lt_top
  have hdom : MemLp ((annulus M).indicator (fun _ : Fock.Momentum => |g| * M^2)) 2 volume :=
    memLp_indicator_const 2 (annulus_measurable M).nullMeasurableSet _ (Or.inr hfinite)
  have hm : AEStronglyMeasurable (annularInfraredRow g M) volume :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.div (measurable_norm.pow_const 2))).indicator
        (annulus_measurable M)).aestronglyMeasurable
  apply hdom.mono' hm
  apply Filter.Eventually.of_forall
  intro q
  by_cases hq : q ∈ annulus M
  · have hqp : 0 < ‖q‖ := lt_of_lt_of_le (inv_pos.mpr hMp) hq.1
    have hinv : ‖q‖⁻¹ ≤ M := (inv_le_comm₀ hqp hMp).mpr hq.1
    have hs : (‖q‖⁻¹)^2 ≤ M^2 := by nlinarith [inv_nonneg.mpr hqp.le]
    simp only [annularInfraredRow,Set.indicator_of_mem hq,Complex.norm_real,Real.norm_eq_abs,
      div_eq_mul_inv]
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖q‖))]
    simpa only [inv_pow] using mul_le_mul_of_nonneg_left hs (abs_nonneg g)
  · simp only [annularInfraredRow,Set.indicator_of_notMem hq,norm_zero]
    exact le_rfl

/-- L2 annular representative; no global infrared L2 vector is introduced. -/
def annularInfraredVector (g M : ℝ) (hM : 1 ≤ M) : Fock.OneParticleSpace :=
  (annularInfraredRow_memLp g M hM).toLp (annularInfraredRow g M)

theorem annularInfraredVector_ae (g M : ℝ) (hM : 1 ≤ M) :
    annularInfraredVector g M hM =ᵐ[volume] annularInfraredRow g M :=
  (annularInfraredRow_memLp g M hM).coeFn_toLp

end WeakCoupling.GroundSource.Saturation
