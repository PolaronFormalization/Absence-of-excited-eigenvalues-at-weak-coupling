module

public import WeakCoupling.Threshold.Form.SourcePairings
public import WeakCoupling.SelfEnergy.StaticBounded
public import WeakCoupling.GroundSource.Identity.Singular

/-!
# The one-particle source pairing

The source functional depends on the one-particle projection of the full source vector.
Its pairing formula identifies that projection in the saturation argument.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.GroundSource.Saturation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

/-- The source functional sees exactly the one-particle projection of the true source. -/
theorem source_linear_pairing :
    Energy.translatedLinearSource g 0 (GroundSource.oneEnergy e he g hg hs) =
      -(Resolvent.Auxiliary.selfEnergy e 0 he g hg hs : ℂ) := by
  have hconj := (Threshold.Form.translatedLinearSource_star_integral g 0 (GroundSource.oneEnergy e he g hg hs)).2
  have hload : (starRingEnd ℂ) (Energy.translatedLinearSource g 0 (GroundSource.oneEnergy e he g hg hs)) =
      Symmetry.highFiberSourceLoad g (-(0 : Fock.Momentum)) 1 (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs) := by
    rw [hconj]
    change _ = Energy.sourceLoad g (-(0 : Fock.Momentum))
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs : EnergySpace (-(0 : Fock.Momentum)))
    rw [←GroundSource.energy_val e he g hg hs,neg_zero,Energy.sourceLoad_integral]
    apply integral_congr_ae
    have hf := GroundSource.oneEnergy_physical e he g hg hs
    have hz := GroundSource.energy_physical e he g hg hs
    filter_upwards [Filter.Eventually.of_forall (fun k => congrArg (fun f : Fock.OneParticleSpace => f k) hf)] with k hk
    rw [add_zero,hk,hz]
  have hvalue : Symmetry.highFiberSourceLoad g (-(0 : Fock.Momentum)) 1
      (Resolvent.Auxiliary.groundSourceEnergy e 0 he g hg hs) = -(Resolvent.Auxiliary.selfEnergy e 0 he g hg hs : ℂ) := by
    rw [SelfEnergy.groundSourceEnergy_bounded_pairing]
    have h := congrArg (fun z : ℂ => -z) (SelfEnergy.value_bounded_complex e 0 he g hg hs)
    simpa only [neg_neg] using h.symm
  have h0 : (starRingEnd ℂ) (Energy.translatedLinearSource g 0 (GroundSource.oneEnergy e he g hg hs)) =
      -(Resolvent.Auxiliary.selfEnergy e 0 he g hg hs : ℂ) := hload.trans hvalue
  have h := congrArg (starRingEnd ℂ) h0
  rw [Complex.conj_conj,map_neg,Complex.conj_ofReal] at h
  exact h

/-- At the vacuum root the linear source pairing is minus the root energy. -/
theorem source_linear_pairing_of_anchor
    (hanchor : Resolvent.Auxiliary.selfEnergy e 0 he g hg hs = e) :
    Energy.translatedLinearSource g 0 (GroundSource.oneEnergy e he g hg hs) = -(e : ℂ) := by
  rw [source_linear_pairing,hanchor]

end WeakCoupling.GroundSource.Saturation
