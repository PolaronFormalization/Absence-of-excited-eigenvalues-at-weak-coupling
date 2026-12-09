module

public import WeakCoupling.Kernel.Cancellation.MomentumDifferences
public import WeakCoupling.Kernel.Cancellation.PsiZeroQuadratic

/-!
# Psi Bound

The two contributions are the even zero-momentum quadratic term and the mixed P,q
difference, with constants fixed before coupling.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

/-- The source's two contributions are the even zero-momentum quadratic
term and the mixed P,q difference, with constants fixed before coupling. -/
theorem psi_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q : Fock.Momentum), ‖P‖ ≤ 1/4 →
      |Kernel.Regularity.psi e he g hg hs P q| ≤ C*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖) := by
  obtain ⟨A,hA,hZero⟩ := psi_zero_quadratic_uniform
  obtain ⟨B,hB,hDiff⟩ := momentumDifferences_uniform
  refine ⟨A+B,by positivity,?_⟩
  intro e he g hg hs P q hP
  have hz := hZero e he g hg hs q
  have hd := (hDiff e he g hg hs P hP).1 q
  have ht := abs_add_le (Kernel.Regularity.psi e he g hg hs P q-Kernel.Regularity.psi e he g hg hs 0 q)
    (Kernel.Regularity.psi e he g hg hs 0 q)
  simp only [sub_add_cancel] at ht
  have hquad : A*(Analysis.Measure.omega q)^2 ≤ (A+B)*(Analysis.Measure.omega q)^2 :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (sq_nonneg _)
  have hlin : B*‖P‖*Analysis.Measure.omega q ≤ (A+B)*‖P‖*Analysis.Measure.omega q :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (norm_nonneg P)) (Analysis.Measure.omega_nonneg q)
  calc
    _ ≤ B*‖P‖*Analysis.Measure.omega q+A*(Analysis.Measure.omega q)^2 := ht.trans (add_le_add hd hz)
    _ ≤ (A+B)*‖P‖*Analysis.Measure.omega q+(A+B)*(Analysis.Measure.omega q)^2 := add_le_add hlin hquad
    _ = _ := by ring

end WeakCoupling.Kernel.Cancellation
