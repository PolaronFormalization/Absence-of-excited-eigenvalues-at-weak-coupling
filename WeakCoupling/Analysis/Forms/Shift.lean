module

public import MathPhys.Analysis.Forms.Representation

/-!
# The kernel of a coercive form's shifted operator

For c at least the coercive form's prescribed shift, the equation A u + c u = 0 forces u
= 0. The proof uses the strict lower bound in the energy norm and the physical
embedding.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace

namespace WeakCoupling.Analysis.Forms

theorem shift_kernel {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (d : MathPhys.CoerciveForm V H) (c : ℝ) (hc : d.shift ≤ c)
    (u : (MathPhys.CoerciveForm.associatedOperator d).domain)
    (hz : MathPhys.CoerciveForm.associatedOperator d u+(c : ℂ) • (u : H)=0) : (u : H)=0 := by
  let x := MathPhys.CoerciveForm.formCoordinate d u
  have hx : d.embedding x=(u : H) := MathPhys.CoerciveForm.formCoordinate_embedding d u
  have hform := MathPhys.CoerciveForm.associatedOperator_form_identity d u x
  rw [hx] at hform
  have hi := congrArg (fun z : H => (⟪(u : H),z⟫_ℂ).re) hz
  have hscalar : (⟪(u : H),(c : ℂ) • (u : H)⟫_ℂ).re=c*‖(u : H)‖^2 := by
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((c : ℂ)*(‖(u : H)‖ : ℂ)^2).re=c*‖(u : H)‖^2
    norm_cast
  have hdiag : (d.form x x).re+c*‖(u : H)‖^2=0 := by
    rw [hform]
    simpa only [inner_add_right,Complex.add_re,inner_zero_right,Complex.zero_re,hscalar] using hi
  have hlower := d.lower_bound x
  simp only [MathPhys.Form.diagonal, hx] at hlower
  have hnorm : ‖x‖^2=0 := by
    have hneg : (d.shift-c)*‖(u : H)‖^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (sq_nonneg _)
    have hprod : d.lower*‖x‖^2 ≤ 0 := by linarith
    have hle : ‖x‖^2 ≤ 0 := by
      by_contra h
      have hpos := mul_pos d.lower_pos (lt_of_not_ge h)
      linarith
    exact le_antisymm hle (sq_nonneg _)
  have hx0 : x=0 := by
    have : ‖x‖=0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.mp this
  rw [←hx,hx0,map_zero]

end WeakCoupling.Analysis.Forms
