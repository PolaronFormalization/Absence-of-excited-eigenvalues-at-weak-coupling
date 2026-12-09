module

public import WeakCoupling.Threshold.Positivity.Square
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# Threshold — Positivity — Zero

Positivity of the zero-momentum threshold form from the saturation identity.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Threshold.Positivity

/-- Zero-momentum positivity on the complete one-particle form domain. -/
theorem zero_nonnegative : ∃ s : ℝ, 0 < s ∧
    ∀ g : ℝ, g ≠ 0 → |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hquarter : |g| ≤ 1/4,
      ∃ heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ LinearPMap.groundEnergy (hamiltonian g 0),
      ∃ hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8,
      ∀ f : Energy.OneParticleSpace 0,
        0 ≤ (Kernel.Construction.translatedThresholdForm (LinearPMap.groundEnergy (hamiltonian g 0)) he g
          hquarter heLower hquadratic 0 (by simp) f f).re := by
  obtain ⟨CD,sS,hCD,hsS,hS⟩ := GroundSource.Saturation.saturation_of_small_coupling
  obtain ⟨sT,hsT,hT⟩ := Kernel.Construction.ground_reference_smallness
  obtain ⟨CK,hCK,hDist⟩ := Threshold.Operator.hilbertOperator_distance_uniform
  obtain ⟨a,ha,haC⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) (CD+CK)
  refine ⟨min sS (min sT a),lt_min hsS (lt_min hsT ha),?_⟩
  intro g hg0 hgs
  have hgS : |g| < sS := hgs.trans_le (min_le_left _ _)
  have hgT : |g| < sT := hgs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hga : |g| < a := hgs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he,hg,haux,hCD0,hquad,hSat⟩ := hS g hg0 hgS
  obtain ⟨_he,_hg,_haux,hquarter,heLower,hquadratic⟩ := hT g hgT
  have hsq : g^2 ≤ |g| := by nlinarith [abs_nonneg g,sq_abs g]
  have hTiny : (CD+CK)*g^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hsq (add_pos hCD hCK).le).trans
      ((mul_le_mul_of_nonneg_left hga.le (add_pos hCD hCK).le).trans haC.le)
  have hN := (hDist _ he g hg haux CD hCD0 hquad 0 (by simp)).trans hTiny
  refine ⟨he,hquarter,heLower,hquadratic,?_⟩
  intro f
  exact form_zero_nonnegative _ he g hg haux CD hCD0 hquad
    hquarter heLower hquadratic hN hSat f

end WeakCoupling.Threshold.Positivity
