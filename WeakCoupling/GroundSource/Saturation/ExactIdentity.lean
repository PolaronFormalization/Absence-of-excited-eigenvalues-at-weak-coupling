module

public import WeakCoupling.GroundSource.Saturation.InfraredIdentity
public import WeakCoupling.GroundSource.Saturation.Nonintegrability
public import WeakCoupling.Threshold.Operator.Inverse

/-!
# Exact saturation of the inverse response

The cancelled source vectors give the exact zero-momentum inverse-response identity. The
final algebra cancels the strictly positive vacuum scalar.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hanchor : Resolvent.Auxiliary.selfEnergy e 0 he g hg hs = e)
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))-1‖ ≤ 1/2)

include hquarter heLower hquadratic hanchor hN in
/-- Exact saturation of the zero-momentum inverse response, without c0 division. -/
theorem saturation (hg0 : g ≠ 0) :
    ⟪Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)),
      Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
        (Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)))⟫_ℂ =
      (Kernel.Regularity.constant e he g hg hs 0 : ℂ) := by
  let b := Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let u := Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs)
  let d := infraredDifference e he g hg hs CD hCD hquad
  let a := infraredCoefficient e he g hg hs
  have hIR := infrared_identity e he g hg hs CD hCD hquad
    hquarter heLower hquadratic hanchor
  have ha : a = 0 := infrared_coefficient_eq_zero g hg0 d a hIR
  have hd : d = 0 := by
    apply Lp.ext
    filter_upwards [hIR,Lp.coeFn_zero ℂ 2 (volume : Measure Fock.Momentum)] with q hq hz
    change d q = ((g/‖q‖^2 : ℝ) : ℂ)*a at hq
    rw [ha,mul_zero] at hq
    exact hq.trans hz.symm
  have hBu : B u = ((1+e : ℝ) : ℂ) • b := by
    have h : ((1+e : ℝ) : ℂ) • b-B u = 0 := hd
    exact (sub_eq_zero.mp h).symm
  have hpair : ⟪b,u⟫_ℂ = (((1+e)*Kernel.Regularity.constant e he g hg hs 0 : ℝ) : ℂ) := by
    have h : ⟪b,u⟫_ℂ-((1+e : ℝ) : ℂ)*(Kernel.Regularity.constant e he g hg hs 0 : ℂ) = 0 := ha
    simpa only [Complex.ofReal_mul] using sub_eq_zero.mp h
  have hR := (Threshold.Operator.hilbertInverse_spec e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) hN).1
  have hRB : R.comp B = ContinuousLinearMap.id ℂ Fock.OneParticleSpace := hR
  exact saturation_of_cancelled_vectors B R b u (1+e) (Kernel.Regularity.constant e he g hg hs 0)
    (by linarith [he.1]) hRB hBu hpair

end WeakCoupling.GroundSource.Saturation
