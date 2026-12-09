module

public import WeakCoupling.Threshold.Form.Polarization
public import WeakCoupling.GroundSource.Saturation.Identity
public import WeakCoupling.Threshold.Operator.Inverse

/-!
# Square

The zero-momentum saturation identity rewrites the threshold quadratic form as a
nonnegative square.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Positivity

/-- The zero-momentum square uses a finite scalar functional, never a t0 vector. -/
theorem complete_square (B : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace)
    (b x u : Fock.OneParticleSpace) (a : ℂ) (c : ℝ)
    (hB : B.adjoint = B) (hBx : B x = b) (hc : ⟪b,x⟫_ℂ = (c : ℂ)) :
    ⟪u,B u⟫_ℂ+(c : ℂ)*(starRingEnd ℂ) a*a+
        (starRingEnd ℂ) a*⟪b,u⟫_ℂ+⟪u,b⟫_ℂ*a =
      ⟪u+a • x,B (u+a • x)⟫_ℂ := by
  have hxu : ⟪x,B u⟫_ℂ = ⟪b,u⟫_ℂ := by
    have h := B.adjoint_inner_left u x
    rw [hB,hBx] at h
    exact h.symm
  have hxb : ⟪x,b⟫_ℂ = (c : ℂ) := by
    have h : ⟪x,b⟫_ℂ = (starRingEnd ℂ) ⟪b,x⟫_ℂ := (inner_conj_symm x b).symm
    rw [hc,Complex.conj_ofReal] at h
    exact h
  simp only [map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,hBx,hxu,hxb]
  ring

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))-1‖ ≤ 1/2)
    (hSat : GroundSource.Saturation.Identity CD e he g hg hs hCD hquad)

include hquarter heLower hquadratic hN hSat in
theorem form_zero_square (f : Energy.OneParticleSpace 0) :
    Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) f f =
      ⟪Threshold.Form.radialMap f+Energy.translatedLinearSource g 0 f •
          Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
            (Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))),
        Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
          (Threshold.Form.radialMap f+Energy.translatedLinearSource g 0 f •
            Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
              (Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))))⟫_ℂ := by
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  let b := Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
  have hBx : B (R b) = b := by
    have hI := (Threshold.Operator.hilbertInverse_spec e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) hN).2.1
    exact congrArg (fun T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => T b) hI
  exact (Threshold.Form.polarized_decomposition e he g hg hs CD hCD hquad
    hquarter heLower hquadratic 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) f f).trans
      (complete_square B b (R b) (Threshold.Form.radialMap f) (Energy.translatedLinearSource g 0 f)
        (Kernel.Regularity.constant e he g hg hs 0)
        (Threshold.Operator.hilbertOperator_isSelfAdjoint e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))) hBx hSat)

include hquarter heLower hquadratic hN hSat in
theorem form_zero_nonnegative (f : Energy.OneParticleSpace 0) :
    0 ≤ (Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) f f).re := by
  rw [form_zero_square e he g hg hs CD hCD hquad hquarter heLower hquadratic hN hSat]
  exact (by positivity : (0 : ℝ) ≤ ‖Threshold.Form.radialMap f+Energy.translatedLinearSource g 0 f •
    Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four))
      (Threshold.Operator.sourceVector e he g hg hs 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)))‖^2/2).trans
    (Threshold.Operator.hilbertOperator_quadratic_lower e he g hg hs CD hCD hquad 0 (norm_zero.trans_le (div_nonneg zero_le_one zero_le_four)) hN _)

end WeakCoupling.Threshold.Positivity
