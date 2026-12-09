module

public import WeakCoupling.WeightedEquation.Solution.Neumann
public import WeakCoupling.Threshold.Operator.Multiplier

/-!
# Equation

The normalized and original weighted equations are equivalent. The Neumann solution
satisfies the original equation and is unique among bounded solutions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Solution

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)

include hCD hquad in
theorem m_bound (q : Fock.Momentum) :
    ‖Threshold.Operator.diagonalMultiplier e he g hg hs q‖ ≤ 1+CD*g^2 := by
  have h := Threshold.Operator.diagonalMultiplier_sub_one_bound e he g hg hs CD hCD hquad q
  have ht := abs_add_le (Threshold.Operator.diagonalMultiplier e he g hg hs q-1) (1 : ℝ)
  simp only [sub_add_cancel,abs_one] at ht
  have hh : |Threshold.Operator.diagonalMultiplier e he g hg hs q-1|+1 ≤ CD*g^2+1 :=
    by simpa only [add_comm] using (add_le_add_right h 1)
  have hfinal := ht.trans hh
  simpa only [Real.norm_eq_abs,add_comm] using hfinal

def multiplier :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  WeightedEquation.Operator.linftyMultiplier (Threshold.Operator.diagonalMultiplier e he g hg hs)
    (Threshold.Operator.diagonalMultiplier_measurable e he g hg hs) (1+CD*g^2)
    (Eventually.of_forall (m_bound e he g hg hs CD hCD hquad))

theorem multiplier_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    multiplier e he g hg hs CD hCD hquad f =ᵐ[volume]
      (fun q => Threshold.Operator.diagonalMultiplier e he g hg hs q*f q) :=
  WeightedEquation.Operator.linftyMultiplier_ae _ _ _ _ f

theorem multiplier_inverse_right (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    multiplier e he g hg hs CD hCD hquad
      (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower f) = f := by
  apply Lp.ext
  filter_upwards [multiplier_ae e he g hg hs CD hCD hquad
      (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower f),
    WeightedEquation.Operator.inverseLinftyMultiplier_ae e he g hg hs hLower f] with q hm hi
  rw [hm,hi,←mul_assoc,mul_inv_cancel₀ (show Threshold.Operator.diagonalMultiplier e he g hg hs q ≠ 0 by
    have h := hLower q; linarith),one_mul]

theorem multiplier_inverse_left (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
      (multiplier e he g hg hs CD hCD hquad f) = f := by
  apply Lp.ext
  filter_upwards [WeightedEquation.Operator.inverseLinftyMultiplier_ae e he g hg hs hLower
      (multiplier e he g hg hs CD hCD hquad f),
    multiplier_ae e he g hg hs CD hCD hquad f] with q hi hm
  rw [hi,hm,←mul_assoc,inv_mul_cancel₀ (show Threshold.Operator.diagonalMultiplier e he g hg hs q ≠ 0 by
    have h := hLower q; linarith),one_mul]

variable (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

def operator :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  multiplier e he g hg hs CD hCD hquad+
    (g^2) • WeightedEquation.Operator.linftyOperator e he g hg hs P hP

theorem iff_normalized (z : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    operator e he g hg hs CD hCD hquad P hP z = WeightedEquation.Operator.linftySource e he g hg hs P hP ↔
    (1+perturbation e he g hg hs hLower P hP) z =
      WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower (WeightedEquation.Operator.linftySource e he g hg hs P hP) := by
  let M := multiplier e he g hg hs CD hCD hquad
  let I := WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
  let L := WeightedEquation.Operator.linftyOperator e he g hg hs P hP
  have hIM (f) : I (M f) = f := multiplier_inverse_left e he g hg hs hLower CD hCD hquad f
  have hMI (f) : M (I f) = f := multiplier_inverse_right e he g hg hs hLower CD hCD hquad f
  change M z+g^2 • L z = _ ↔ z+g^2 • I (L z) = _
  constructor
  · intro h
    have hi := congrArg I h
    simpa only [map_add,map_smul,hIM] using hi
  · intro h
    have hm := congrArg M h
    have hMIchi : M (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
        (WeightedEquation.Operator.linftySource e he g hg hs P hP)) = WeightedEquation.Operator.linftySource e he g hg hs P hP :=
      multiplier_inverse_right e he g hg hs hLower CD hCD hquad _
    have hm' : M z+g^2 • L z = M (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower
        (WeightedEquation.Operator.linftySource e he g hg hs P hP)) := by
      simpa only [map_add,map_smul,hMI] using hm
    exact hm'.trans hMIchi

variable (hSmall : ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hSmall in
theorem solution_equation :
    operator e he g hg hs CD hCD hquad P hP
      (solution e he g hg hs hLower P hP) = WeightedEquation.Operator.linftySource e he g hg hs P hP :=
  (iff_normalized e he g hg hs hLower CD hCD hquad P hP _).mpr
    (solution_normalized e he g hg hs hLower P hP hSmall)

include hSmall in
theorem solution_unique (z : Lp ℝ ⊤ (volume : Measure Fock.Momentum))
    (hz : operator e he g hg hs CD hCD hquad P hP z = WeightedEquation.Operator.linftySource e he g hg hs P hP) :
    z = solution e he g hg hs hLower P hP := by
  let T := 1+perturbation e he g hg hs hLower P hP
  let N := normalizedInverse e he g hg hs hLower P hP
  have hleft : Function.LeftInverse N T := by
    intro f
    have hp := (normalizedInverse_spec e he g hg hs hLower P hP hSmall).1
    exact (mul_apply_eq_comp N T f).symm.trans
      ((congrArg (fun A : Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) => A f) hp).trans
        (one_apply_eq_self f))
  apply hleft.injective
  exact ((iff_normalized e he g hg hs hLower CD hCD hquad P hP z).mp hz).trans
    (solution_normalized e he g hg hs hLower P hP hSmall).symm

end WeakCoupling.WeightedEquation.Solution
