module

public import WeakCoupling.GroundSource.Saturation.ExactIdentity
public import WeakCoupling.Resolvent.Auxiliary.Construction
public import WeakCoupling.Kernel.Construction.FormCorrectionGround

/-!
# Saturation at zero total momentum

Infrared nonintegrability forces exact saturation of the zero-momentum inverse response.
The conclusion holds for every sufficiently small nonzero signed coupling.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

/-- Unnormalized zero-momentum inverse response; no normalization by c0. -/
def Identity (CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2) : Prop :=
  ⟪Threshold.Operator.sourceVector e he g hg hs 0 (by simp),
    Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (by simp)
      (Threshold.Operator.sourceVector e he g hg hs 0 (by simp))⟫_ℂ =
    (Kernel.Regularity.constant e he g hg hs 0 : ℂ)

/-- A single preliminary cutoff works for every sufficiently small nonzero signed coupling. -/
theorem saturation_of_small_coupling : ∃ CD s : ℝ, 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, g ≠ 0 → |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-
          LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      Identity CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad := by
  obtain ⟨CD,C,sO,hCD,hC,hsO,hO⟩ := Threshold.Operator.ground_smallness
  obtain ⟨sT,hsT,hT⟩ := Kernel.Construction.ground_reference_smallness
  obtain ⟨sA,hsA,hA⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨CD,min sO (min sT sA),hCD,lt_min hsO (lt_min hsT hsA),?_⟩
  intro g hg0 hgs
  have hgO : |g| < sO := hgs.trans_le (min_le_left _ _)
  have hgT : |g| < sT := hgs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hgA : |g| < sA := hgs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he,hg,haux,hCD0,hquad,hControl,_⟩ := hO g hgO
  obtain ⟨_he,_hg,_haux,hquarter,heLower,hquadratic⟩ := hT g hgT
  obtain ⟨_heA,_hgA,_hauxA,hanchor⟩ := hA g hgA
  refine ⟨he,hg,haux,hCD0,hquad,?_⟩
  exact saturation _ he g hg haux CD hCD0 hquad hquarter heLower hquadratic
    hanchor (hControl 0 (by simp)).2 hg0

end WeakCoupling.GroundSource.Saturation
