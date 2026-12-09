module

public import WeakCoupling.Threshold.Form.Polarization
public import WeakCoupling.Kernel.Construction.FormVacuumProduct

/-!
# Zero-momentum translation and source pairing

Momentum and energy-space translations by zero are identities. The source functional and
the rank-one source operator therefore have explicit untranslated pairing formulas.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

theorem momentumTranslation_zero (f : Fock.OneParticleSpace) : Energy.momentumTranslation 0 f = f := by
  apply Lp.ext
  simpa only [add_zero] using Energy.momentumTranslation_ae 0 f

theorem energyTranslation_zero (f : Energy.OneParticleSpace 0) : Energy.translation 0 f = f := by
  apply (Energy.isolatedEnergyCoordinates 0).injective
  rw [Energy.translation_coordinates,momentumTranslation_zero]

theorem energyTranslation_zero_symm (f : Energy.OneParticleSpace 0) :
    (Energy.translation 0).symm f = f := by
  apply (Energy.translation 0).injective
  rw [LinearIsometryEquiv.apply_symm_apply,energyTranslation_zero]

theorem sourceLinear_zero (g : ℝ) (f : Energy.OneParticleSpace 0) :
    Feshbach.sourceLinear g 0 f = Energy.translatedLinearSource g 0 f := by
  rw [(Kernel.Construction.onePhononSourceLinear_integral g 0 f).2,Energy.translatedLinearSource_integral]
  simp only [add_zero]

theorem sourceOperator_zero_pairing (g : ℝ) (f h : Energy.OneParticleSpace 0) :
    ⟪f,Feshbach.sourceOperator g 0 h⟫_ℂ =
      (starRingEnd ℂ) (Energy.translatedLinearSource g 0 f)*Energy.translatedLinearSource g 0 h := by
  rw [Feshbach.sourceOperator,ContinuousLinearMap.comp_apply,
    (Feshbach.sourceLinear g 0).adjoint_inner_right,RCLike.inner_apply',
    sourceLinear_zero,sourceLinear_zero]

end WeakCoupling.GroundSource.Saturation
