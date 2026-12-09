module

public import WeakCoupling.SelfEnergy.CoordinateDerivatives
public import WeakCoupling.Analysis.Calculus.BilinearNorm
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate entries of the Hessian

Second coordinate derivatives of the self-energy identify the matrix entries of its second Fréchet derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.SelfEnergy

private theorem second_partial_eq (F : (Fin 3 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (q : Fin 3 → ℝ) (i j : Fin 3) :
    Analysis.Calculus.coordinatePartial i (Analysis.Calculus.coordinatePartial j F) q =
      fderiv ℝ (fderiv ℝ F) q (Pi.single i 1) (Pi.single j 1) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
  have he : Analysis.Calculus.coordinatePartial j F = fun p => fderiv ℝ F p (Pi.single j 1) := by
    funext p
    exact Analysis.Calculus.coordinatePartial_eq_fderiv j F p (hF.differentiable (by norm_num) p)
  rw [he,Analysis.Calculus.coordinatePartial_eq_fderiv i _ q
    ((hd.differentiable (by norm_num) q).clm_apply (differentiableAt_const (Pi.single j 1)))]
  rw [fderiv_clm_apply (hd.differentiable (by norm_num) q) (differentiableAt_const (Pi.single j 1))]
  simp

theorem hessian_basis_eq_multiPartial (F : (Fin 3 → ℝ) → ℝ)
    (hF : ContDiff ℝ 2 F) (q : Fin 3 → ℝ) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ F) q (Pi.single i 1) (Pi.single j 1) =
      Analysis.Calculus.coordinateMultiPartial ((Pi.single i 1 : Fin 3 → ℕ)+Pi.single j 1) F q := by
  have hord (a b : Fin 3) (hab : a ≤ b) :
      fderiv ℝ (fderiv ℝ F) q (Pi.single a 1) (Pi.single b 1) =
        Analysis.Calculus.coordinateMultiPartial ((Pi.single a 1 : Fin 3 → ℕ)+Pi.single b 1) F q := by
    have h := (second_partial_eq F hF q a b).symm
    fin_cases a <;> fin_cases b <;> norm_num at hab
    all_goals simpa [Analysis.Calculus.coordinateMultiPartial,List.ofFn_succ,Analysis.Calculus.coordinateBlocksPartial,
      Analysis.Calculus.coordinateIterate,Pi.single_apply] using h
  rcases le_total i j with hij | hji
  · exact hord i j hij
  · rw [(hF.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq]
    simpa only [add_comm] using hord j i hji

end WeakCoupling.SelfEnergy
