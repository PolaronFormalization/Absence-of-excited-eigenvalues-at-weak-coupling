module

public import WeakCoupling.Threshold.Form.RadialMap

/-!
# Energy-space tests supported on annuli

Annuli with outer radius at least one supply admissible one-particle energy-space tests.
Their cutoff and weight properties support the infrared comparison.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WeakCoupling.GroundSource.Saturation

open scoped Classical

/-- The manuscript's annulus, with a real radius at least one. -/
def annulus (M : ℝ) : Set Fock.Momentum := {q | M⁻¹ ≤ ‖q‖ ∧ ‖q‖ ≤ M}

/-- The bounded radial multiplier used to form annular test vectors. -/
def annularRatio (M : ℝ) (q : Fock.Momentum) : ℂ :=
  if q ∈ annulus M then ((Energy.oneParticleWeight 0 q/‖q‖ : ℝ) : ℂ) else 0

theorem annularRatio_measurable (M : ℝ) : Measurable (annularRatio M) := by
  have hA : MeasurableSet (annulus M) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  exact Measurable.ite hA (Complex.continuous_ofReal.measurable.comp
    ((Energy.oneParticleWeight_measurable 0).div measurable_norm)) measurable_const

theorem annularRatio_bound (M : ℝ) (hM : 1 ≤ M) :
    ∀ᵐ q : Fock.Momentum ∂volume, ‖annularRatio M q‖ ≤ (1+M)*M := by
  apply Filter.Eventually.of_forall
  intro q
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  by_cases hq : q ∈ annulus M
  · have hqp : 0 < ‖q‖ := lt_of_lt_of_le (inv_pos.mpr hMp) hq.1
    have hw : Energy.oneParticleWeight 0 q ≤ 1+M := by
      have hs : Energy.oneParticleWeight 0 q ^ 2 = 1+‖q‖^2 := by
        unfold Energy.oneParticleWeight
        rw [sub_zero,Real.sq_sqrt (by positivity)]
      have hn := Energy.oneParticleWeight_ge_one 0 q
      nlinarith [hq.2,norm_nonneg q]
    have hinv : ‖q‖⁻¹ ≤ M := (inv_le_comm₀ hqp hMp).mpr hq.1
    have hw0 : 0 ≤ Energy.oneParticleWeight 0 q :=
      le_trans zero_le_one (Energy.oneParticleWeight_ge_one 0 q)
    have hratio : 0 ≤ Energy.oneParticleWeight 0 q/‖q‖ := div_nonneg hw0 hqp.le
    calc
      ‖annularRatio M q‖ = Energy.oneParticleWeight 0 q/‖q‖ := by
        simp only [annularRatio,ite_eq_left hq,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg hratio]
      _ ≤ (1+M)*M := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hw hinv (inv_nonneg.mpr hqp.le) (by linarith)
  · simp only [annularRatio,ite_eq_right hq,norm_zero]
    positivity

/-- An Q1 test obtained by dividing an annular L2 input by its radius. -/
def annularTest (M : ℝ) (hM : 1 ≤ M) (z : Fock.OneParticleSpace) : Energy.OneParticleSpace 0 :=
  (Energy.isolatedEnergyCoordinates 0).symm
    (MathPhys.L2.boundedMultiplier (annularRatio M) (annularRatio_measurable M)
      (annularRatio_bound M hM) z)

theorem annularTest_radial (M : ℝ) (hM : 1 ≤ M) (z : Fock.OneParticleSpace)
    (hz : ∀ᵐ q ∂volume, q ∉ annulus M → z q = 0) :
    Threshold.Form.radialMap (annularTest M hM z) = z := by
  let f := annularTest M hM z
  have hf := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0) f
  have hm := MathPhys.L2.boundedMultiplier_ae (annularRatio M)
    (annularRatio_measurable M) (annularRatio_bound M hM) z
  have hr := Threshold.Form.radialMap_ae f
  apply Lp.ext
  filter_upwards [hf,hm,hr,hz] with q hf hm hr hz
  change (Energy.oneParticleWeight 0 q : ℂ)*Energy.oneParticleEmbedding 0 f q =
    Energy.isolatedEnergyCoordinates 0 f q at hf
  have hcoord : Energy.isolatedEnergyCoordinates 0 f =
      MathPhys.L2.boundedMultiplier (annularRatio M) (annularRatio_measurable M)
        (annularRatio_bound M hM) z := (Energy.isolatedEnergyCoordinates 0).apply_symm_apply _
  rw [hcoord,←hm] at hf
  rw [hr]
  by_cases hq : q ∈ annulus M
  · have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hqp : 0 < ‖q‖ := lt_of_lt_of_le (inv_pos.mpr hMp) hq.1
    have hw : (Energy.oneParticleWeight 0 q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (Energy.oneParticleWeight_ge_one 0 q)))
    simp only [annularRatio,ite_eq_left hq,smul_eq_mul,Complex.ofReal_div] at hf
    have hn : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqp.ne'
    apply mul_left_cancel₀ hw
    calc
      (Energy.oneParticleWeight 0 q : ℂ)*((‖q‖ : ℂ)*Energy.oneParticleEmbedding 0 f q) =
          (‖q‖ : ℂ)*((Energy.oneParticleWeight 0 q : ℂ)*Energy.oneParticleEmbedding 0 f q) := by ring
      _ = (‖q‖ : ℂ)*(((Energy.oneParticleWeight 0 q : ℂ)/(‖q‖ : ℂ))*z q) := by rw [hf]
      _ = (Energy.oneParticleWeight 0 q : ℂ)*z q := by field_simp
  · have hz0 := hz hq
    simp only [annularRatio,ite_eq_right hq,zero_smul] at hf
    have hw : (Energy.oneParticleWeight 0 q : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (Energy.oneParticleWeight_ge_one 0 q)))
    have hf0 := (mul_eq_zero.mp hf).resolve_left hw
    rw [hf0,hz0,mul_zero]

end WeakCoupling.GroundSource.Saturation
