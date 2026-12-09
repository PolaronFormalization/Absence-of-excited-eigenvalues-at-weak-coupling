module

public import WeakCoupling.GroundSource.Saturation.ThresholdSource
public import WeakCoupling.GroundSource.Saturation.SourceCollection
public import WeakCoupling.GroundSource.Saturation.AnnularPairing
public import WeakCoupling.Threshold.Form.Polarization
public import Mathlib.Tactic.LinearCombination

/-!
# Weak cancellation of source decompositions

The two mixed decompositions of the source have equal pairings. Their difference gives
the weak cancellation identity, including its annular specialization.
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

include hquarter heLower hquadratic hanchor in
/-- Equality of the source and direct mixed decompositions, before any infrared division. -/
theorem weak_cancellation (w : Energy.OneParticleSpace 0) :
    ⟪Threshold.Form.radialMap w,
      ((1+e : ℝ) : ℂ) • Threshold.Operator.sourceVector e he g hg hs 0 (by simp)-
        Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (by simp)
          (Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs))⟫_ℂ =
      (starRingEnd ℂ) (Energy.translatedLinearSource g 0 w)*
        (⟪Threshold.Operator.sourceVector e he g hg hs 0 (by simp),
          Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs)⟫_ℂ-
            ((1+e : ℝ) : ℂ)*(Kernel.Regularity.constant e he g hg hs 0 : ℂ)) := by
  let f0 := GroundSource.oneEnergy e he g hg hs
  let b := Threshold.Operator.sourceVector e he g hg hs 0 (by simp)
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (by simp)
  let u := Threshold.Form.radialMap f0
  let z := Threshold.Form.radialMap w
  let L := (starRingEnd ℂ) (Energy.translatedLinearSource g 0 w)
  let c : ℂ := (Kernel.Regularity.constant e he g hg hs 0 : ℂ)
  have hO := (threshold_source_pairing e he g hg hs hquarter heLower hquadratic hanchor w).trans
    (right_source_collected e he g hg hs w)
  have hP := Threshold.Form.polarized_decomposition e he g hg hs CD hCD hquad
    hquarter heLower hquadratic 0 (by simp) w f0
  have hell := source_linear_pairing_of_anchor e he g hg hs hanchor
  have hsum : ⟪z,B u⟫_ℂ+c*L*(-(e : ℂ))+L*⟪b,u⟫_ℂ+⟪z,b⟫_ℂ*(-(e : ℂ)) = c*L+⟪z,b⟫_ℂ := by
    have h := hP.symm.trans hO
    rw [hell] at h
    exact h
  change ⟪z,((1+e : ℝ) : ℂ) • b-B u⟫_ℂ = L*(⟪b,u⟫_ℂ-((1+e : ℝ) : ℂ)*c)
  rw [inner_sub_right,inner_smul_right]
  simp only [Complex.ofReal_add,Complex.ofReal_one]
  linear_combination -hsum

include hquarter heLower hquadratic hanchor in
/-- Annular tests yield the infrared distributional equality. -/
theorem annular_weak_cancellation (M : ℝ) (hM : 1 ≤ M) (z : Fock.OneParticleSpace)
    (hz : ∀ᵐ q ∂volume, q ∉ annulus M → z q = 0) :
    ⟪z,((1+e : ℝ) : ℂ) • Threshold.Operator.sourceVector e he g hg hs 0 (by simp)-
      Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (by simp)
        (Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs))⟫_ℂ =
      (∫ q : Fock.Momentum,(starRingEnd ℂ) (z q)*((g/‖q‖^2 : ℝ) : ℂ))*
        (⟪Threshold.Operator.sourceVector e he g hg hs 0 (by simp),
          Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs)⟫_ℂ-
          ((1+e : ℝ) : ℂ)*(Kernel.Regularity.constant e he g hg hs 0 : ℂ)) := by
  have h := weak_cancellation e he g hg hs CD hCD hquad hquarter heLower hquadratic hanchor
    (annularTest M hM z)
  rw [annularTest_radial M hM z hz,(annularTest_source g M hM z hz).2] at h
  exact h

end WeakCoupling.GroundSource.Saturation
