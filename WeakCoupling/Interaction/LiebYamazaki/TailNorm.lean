module

public import WeakCoupling.Interaction.LiebYamazaki.TailExtension
public import WeakCoupling.Analysis.Forms.CutoffApproximation

/-!
# Tail Norm

The uniform tail bound in the mixed form norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction.LiebYamazaki

theorem tail_norm_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ) (P : Fock.Momentum) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P - Interaction.cutoffForm g L hL P‖ ≤
      tailConstant * |g| / Real.sqrt L := by
  let a := Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P - Interaction.cutoffForm g L hL P
  have hC : 0 ≤ tailConstant * |g| / Real.sqrt L :=
    div_nonneg (mul_nonneg tailConstant_pos.le (abs_nonneg g)) (Real.sqrt_nonneg L)
  have hs (w u : EnergySpace P) : a w u = star (a u w) := by
    change Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P w u -
      Interaction.cutoffForm g L hL P w u =
        star (Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P u w -
          Interaction.cutoffForm g L hL P u w)
    exact (congrArg₂ (fun z t : ℂ => z-t)
      (Interaction.cutoffForm_hermitian g Λ (hL.trans_le hLΛ) P w u)
      (Interaction.cutoffForm_hermitian g L hL P w u)).trans (star_sub _ _).symm
  apply (Analysis.form_norm_le_iff a hC).mpr
  exact MathPhys.Form.norm_le_of_diagonal_bound (MathPhys.BoundedForm.toForm a) hs hC
    (tail_diagonal_bound g L Λ hL hLΛ P)

end WeakCoupling.Interaction.LiebYamazaki