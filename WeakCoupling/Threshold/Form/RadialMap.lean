module

public import WeakCoupling.GroundSource.Radial
public import WeakCoupling.Energy.Translation

/-!
# Radial Map

The radial map used in the threshold decomposition, including at zero momentum. Its
boundedness comes from the existing graph coordinates.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Threshold.Form

def radialRatio (q : Fock.Momentum) : ℂ :=
  ((‖q‖/Energy.oneParticleWeight 0 q : ℝ) : ℂ)

private theorem radialRatio_measurable : Measurable radialRatio :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_norm.div (Energy.oneParticleWeight_measurable 0))

private theorem radialRatio_bound : ∀ᵐ q : Fock.Momentum ∂volume, ‖radialRatio q‖ ≤ (1 : ℝ) := by
  apply Filter.Eventually.of_forall
  intro q
  have hw : 0 < Energy.oneParticleWeight 0 q :=
    lt_of_lt_of_le zero_lt_one (Energy.oneParticleWeight_ge_one 0 q)
  have hs : Energy.oneParticleWeight 0 q ^ 2 = 1+‖q‖^2 := by
    unfold Energy.oneParticleWeight
    rw [sub_zero,Real.sq_sqrt (by positivity)]
  have h : ‖q‖ ≤ Energy.oneParticleWeight 0 q := by nlinarith [norm_nonneg q]
  simpa only [radialRatio,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg q) hw.le)] using (div_le_one hw).mpr h

def radialMap : Energy.OneParticleSpace 0 →L[ℂ] Fock.OneParticleSpace :=
  (MathPhys.L2.boundedMultiplier radialRatio (by exact radialRatio_measurable)
    (C := 1) (by exact radialRatio_bound)).comp
    (Energy.isolatedEnergyCoordinates 0).toLinearIsometry.toContinuousLinearMap

theorem radialMap_norm_le : ‖radialMap‖ ≤ 1 := by
  have hm : ‖(MathPhys.L2.boundedMultiplier radialRatio radialRatio_measurable
      radialRatio_bound : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace)‖ ≤ 1 :=
    MathPhys.L2.boundedMultiplier_opNorm_le radialRatio radialRatio_measurable
      (by norm_num : (0 : ℝ) ≤ 1) radialRatio_bound
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have h := (MathPhys.L2.boundedMultiplier radialRatio radialRatio_measurable radialRatio_bound).le_opNorm
    (Energy.isolatedEnergyCoordinates 0 f)
  exact h.trans (by simpa only [LinearIsometryEquiv.norm_map,one_mul] using
    mul_le_mul_of_nonneg_right hm (norm_nonneg (Energy.isolatedEnergyCoordinates 0 f)))

theorem radialMap_ae (f : Energy.OneParticleSpace 0) :
    radialMap f =ᵐ[volume]
      (fun q => (‖q‖ : ℂ)*Energy.oneParticleEmbedding 0 f q) := by
  have hm := MathPhys.L2.boundedMultiplier_ae radialRatio radialRatio_measurable
    radialRatio_bound (Energy.isolatedEnergyCoordinates 0 f)
  have hf := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0) f
  filter_upwards [hm,hf] with q hm hf
  change (radialRatio q) • Energy.isolatedEnergyCoordinates 0 f q = radialMap f q at hm
  change (Energy.oneParticleWeight 0 q : ℂ)*Energy.oneParticleEmbedding 0 f q =
    Energy.isolatedEnergyCoordinates 0 f q at hf
  rw [←hm,←hf]
  have hw : (Energy.oneParticleWeight 0 q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one (Energy.oneParticleWeight_ge_one 0 q)))
  simp only [radialRatio,Complex.ofReal_div,smul_eq_mul]
  field_simp

theorem radialMap_ground (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    radialMap (GroundSource.oneEnergy e he g hg hs) =
      GroundSource.radialVector e he g hg hs := by
  apply Lp.ext
  exact (radialMap_ae _).trans (GroundSource.radialVector_ae e he g hg hs).symm

end WeakCoupling.Threshold.Form
