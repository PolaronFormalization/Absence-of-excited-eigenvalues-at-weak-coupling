module

public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The kernel denominator

The denominator is positive on a neighborhood of the closed momentum region used in the theorem. Its lower bound permits ordinary differentiation of the reciprocal at boundary points.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

/-- The larger open ball is used for ordinary derivatives at the closed
quarter-ball boundary. -/
theorem denominator_pos (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (P : Fock.Momentum) (hP : ‖P‖ < 1/3) : 0 < 1+e-‖P‖^2 := by
  have hn := norm_nonneg P
  nlinarith [he.1]

theorem denominator_contDiffAt (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum)) (ht : ‖t.1‖ < 1/3) :
    ContDiffAt ℝ 3 (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      (((1+e-‖u.1‖^2)⁻¹ : ℝ) : ℂ)) t := by
  have hd : ContDiff ℝ 3 (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => 1+e-‖u.1‖^2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst)
  have hi := hd.contDiffAt.inv (ne_of_gt (denominator_pos e he t.1 ht))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp t hi

theorem denominator_contDiffAt_closedBall (e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum))
    (ht : ‖t.1‖ ≤ 1/4) :
    ContDiffAt ℝ 3 (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      (((1+e-‖u.1‖^2)⁻¹ : ℝ) : ℂ)) t := by
  apply denominator_contDiffAt e he t
  linarith

end WeakCoupling.Kernel.Regularity
