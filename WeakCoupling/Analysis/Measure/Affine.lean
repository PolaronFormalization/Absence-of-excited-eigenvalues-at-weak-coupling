module

public import WeakCoupling.Analysis.Measure.RadialPowers
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Affine

Translations and positive dilations on three-dimensional Euclidean space, with
positivity and finiteness of ball volume.
-/

@[expose] public section

noncomputable section
open MeasureTheory Metric
open scoped ENNReal Pointwise

namespace WeakCoupling.Analysis.Measure

theorem space_translation_preserving (b : Fock.Momentum) :
    MeasurePreserving (fun x : Fock.Momentum => x + b) volume volume :=
  measurePreserving_add_right volume b

theorem space_negation_preserving :
    MeasurePreserving (fun x : Fock.Momentum => -x) volume volume :=
  (LinearIsometryEquiv.neg ℝ : Fock.Momentum ≃ₗᵢ[ℝ] Fock.Momentum).measurePreserving

/-- A reflection in any selected coordinate, on the Euclidean carrier. -/
def coordinateReflection (i : Fin 3) : Fock.Momentum ≃ₗᵢ[ℝ] Fock.Momentum :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin 3 =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem coordinateReflection_apply (i j : Fin 3) (x : Fock.Momentum) :
    coordinateReflection i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [coordinateReflection, h]

theorem coordinateReflection_preserving (i : Fin 3) :
    MeasurePreserving (coordinateReflection i) volume volume :=
  (coordinateReflection i).measurePreserving

theorem space_dilation_map (a : ℝ) (ha : a ≠ 0) :
    Measure.map (fun x : Fock.Momentum => a • x) volume =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) • volume := by
  simpa [Fock.Momentum, abs_inv, abs_pow] using Measure.map_addHaar_smul
    (volume : Measure Fock.Momentum) ha

theorem space_dilation_measure (a : ℝ) (s : Set Fock.Momentum) :
    volume (a • s) = ENNReal.ofReal (|a| ^ 3) * volume s := by
  simp [Fock.Momentum, abs_pow]

theorem space_lintegral_dilation (f : Fock.Momentum → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ) (ha : a ≠ 0) :
    (∫⁻ x : Fock.Momentum, f (a • x)) =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) * ∫⁻ y : Fock.Momentum, f y := by
  rw [← lintegral_map hf (measurable_const_smul a), space_dilation_map a ha,
    lintegral_smul_measure, smul_eq_mul]

theorem space_lintegral_affine (f : Fock.Momentum → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ) (ha : a ≠ 0) (b : Fock.Momentum) :
    (∫⁻ x : Fock.Momentum, f (a • x + b)) =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) * ∫⁻ y : Fock.Momentum, f y := by
  rw [space_lintegral_dilation (fun y => f (y + b))
    (hf.comp (measurable_id.add measurable_const)) a ha,
    lintegral_add_right_eq_self]

theorem space_integral_affine (f : Fock.Momentum → ℂ) (a : ℝ) (b : Fock.Momentum) :
    (∫ x : Fock.Momentum, f (a • x + b)) = (|a| ^ 3)⁻¹ • ∫ y : Fock.Momentum, f y := by
  have h := Measure.integral_comp_smul (volume : Measure Fock.Momentum)
    (fun y => f (y + b)) a
  simpa [Fock.Momentum, abs_inv, abs_pow, integral_add_right_eq_self] using h

theorem space_unitBallVolume_pos : 0 < unitBallVolume :=
  unitBallVolume_pos

theorem space_unitBallVolume_finite : volume (ball (0 : Fock.Momentum) 1) < ∞ :=
  measure_ball_lt_top

theorem space_ball_volume (x : Fock.Momentum) (r : ℝ) (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (unitBallVolume * r ^ 3) := by
  rw [Measure.addHaar_ball_center (volume : Measure Fock.Momentum)]
  exact spaceBallVolume r hr

theorem space_sphere_volume (r : ℝ) : volume (sphere (0 : Fock.Momentum) r) = 0 :=
  spaceSphereVolume r

theorem space_closedBall_volume (r : ℝ) (hr : 0 < r) :
    volume (closedBall (0 : Fock.Momentum) r) =
      ENNReal.ofReal (unitBallVolume * r ^ 3) :=
  spaceClosedBallVolume r hr

theorem space_singleton_volume (x : Fock.Momentum) : volume ({x} : Set Fock.Momentum) = 0 :=
  measure_singleton x

end WeakCoupling.Analysis.Measure
