module

public import WeakCoupling.SelfEnergy.Hessian

/-!
# Multiplier

The diagonal multiplier from the bounded threshold operator. Its value at zero is
prescribed as one; no continuous extension at zero is asserted or needed.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def diagonalMultiplier (q : Fock.Momentum) : ℝ :=
  if q = 0 then 1 else 1 + (Resolvent.Auxiliary.selfEnergy e q he g hg hs-e)/‖q‖^2

theorem diagonalMultiplier_zero :
    diagonalMultiplier e he g hg hs 0 = 1 := by
  simp [diagonalMultiplier]

theorem diagonalMultiplier_measurable :
    Measurable (diagonalMultiplier e he g hg hs) := by
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.add (((SelfEnergy.value_contDiff g e he hg hs).continuous.measurable.sub
      measurable_const).div (measurable_norm.pow_const 2)))

theorem diagonalMultiplier_even :
    Function.Even (diagonalMultiplier e he g hg hs) := by
  intro q
  simp only [diagonalMultiplier,neg_eq_zero,norm_neg,
    SelfEnergy.value_even e q he g hg hs]

theorem diagonalMultiplier_sub_one_bound (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)
    (q : Fock.Momentum) :
    |diagonalMultiplier e he g hg hs q-1| ≤ C*g^2 := by
  by_cases hq : q = 0
  · simp only [hq,diagonalMultiplier_zero,sub_self,abs_zero]
    positivity
  · have hpos : 0 < ‖q‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq)
    rw [diagonalMultiplier,ite_eq_right hq,add_sub_cancel_left,abs_div,
      abs_of_pos hpos]
    exact (div_le_iff₀ hpos).mpr (hquad q)

theorem diagonalMultiplier_lower (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)
    (hsmall : C*g^2 ≤ 1/4) (q : Fock.Momentum) :
    3/4 ≤ diagonalMultiplier e he g hg hs q := by
  have h := (abs_le.mp (diagonalMultiplier_sub_one_bound e he g hg hs C hC hquad q)).1
  linarith

theorem diagonalMultiplier_uniform : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
        ∀ q : Fock.Momentum,
          |diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q-1| ≤ C*g^2 := by
  obtain ⟨C,s,hC,hs,hRS⟩ := SelfEnergy.hessian_bounds
  refine ⟨C,s,hC,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,hsmall,hQ⟩ := hRS g hgs
  rcases hQ with ⟨_,_,_,_,_,_,hquad⟩
  exact ⟨he,hg,hsmall,diagonalMultiplier_sub_one_bound _ he g hg hsmall C hC.le hquad⟩

end WeakCoupling.Threshold.Operator
