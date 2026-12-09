module

public import WeakCoupling.Threshold.Form.Polarization

/-!
# Algebra of the saturated inverse response

A left inverse and a cancelled vector equation identify the inverse response. Cancelling
a strictly positive scalar in the inner-product equality gives exact saturation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

/-- The final saturation algebra divides only by the positive vacuum scalar. -/
theorem saturation_of_cancelled_vectors
    (B R : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace) (b u : Fock.OneParticleSpace)
    (tau c : ℝ) (htau : 0 < tau)
    (hRB : R.comp B = ContinuousLinearMap.id ℂ Fock.OneParticleSpace)
    (hBu : B u = (tau : ℂ) • b)
    (hpair : ⟪b,u⟫_ℂ = ((tau*c : ℝ) : ℂ)) :
    ⟪b,R b⟫_ℂ = (c : ℂ) := by
  have hu : u = (tau : ℂ) • R b := by
    have h := congrArg (fun T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => T u) hRB
    have hr : R (B u) = u := by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using h
    rw [hBu,map_smul] at hr
    exact hr.symm
  have hscalar : (tau : ℂ)*⟪b,R b⟫_ℂ = (tau : ℂ)*(c : ℂ) := by
    have h := hpair
    rw [hu,inner_smul_right,Complex.ofReal_mul] at h
    exact h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr htau.ne') hscalar

end WeakCoupling.GroundSource.Saturation
