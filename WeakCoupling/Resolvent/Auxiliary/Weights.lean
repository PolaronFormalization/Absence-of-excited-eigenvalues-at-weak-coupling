module

public import WeakCoupling.Energy.Basic

/-!
# The auxiliary free-energy weight

The square-root weight is measurable, symmetric under permutations, and at least one on the selected sectors. Below the particle threshold it is extended by one; those sectors are excluded from the auxiliary energy space.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Auxiliary

def weight (n : ℕ) (e : ℝ) (p : Fock.Momentum) (m : ℕ)
    (K : Fock.Configuration m) : ℝ :=
  if n ≤ m then Real.sqrt (Froehlich.Fiber.freeSymbol (-p) m K + 1 - (n : ℝ) - e) else 1

theorem weight_of_ge (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (hnm : n ≤ m)
    (K : Fock.Configuration m) :
    weight n e p m K = Real.sqrt (Froehlich.Fiber.freeSymbol (-p) m K + 1 - (n : ℝ) - e) := by
  rw [weight,ite_eq_left hnm]

theorem weight_below (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (hmn : m < n)
    (K : Fock.Configuration m) : weight n e p m K = 1 := by
  rw [weight,ite_eq_right (Nat.not_le.mpr hmn)]

theorem weight_measurable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (m : ℕ) :
    Measurable (weight n e p m) := by
  unfold weight
  split_ifs
  · exact ((((Froehlich.Fiber.freeSymbol_measurable (-p) m).add_const 1).sub_const (n : ℝ)).sub_const e).sqrt
  · exact measurable_const

theorem weight_permutation (n m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (tau : Equiv.Perm (Fin m)) (K : Fock.Configuration m) :
    weight n e p m (fun i => K (tau i)) = weight n e p m K := by
  simp only [weight,Froehlich.Fiber.freeSymbol_permutation]

theorem weight_ge_one (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (K : Fock.Configuration m) : 1 ≤ weight n e p m K := by
  unfold weight
  split_ifs with hnm
  · apply Real.le_sqrt_of_sq_le
    have hnmr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    unfold Froehlich.Fiber.freeSymbol
    nlinarith [sq_nonneg ‖Fock.sectorMomentum m K - -p‖]
  · exact le_rfl

theorem weight_sq (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hnm : n ≤ m) (K : Fock.Configuration m) :
    weight n e p m K ^ 2 = Froehlich.Fiber.freeSymbol (-p) m K + 1 - (n : ℝ) - e := by
  rw [weight_of_ge n m e p hnm,Real.sq_sqrt]
  have hnmr : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  unfold Froehlich.Fiber.freeSymbol
  nlinarith [sq_nonneg ‖Fock.sectorMomentum m K - -p‖]

/-- Source comparison (weightcompare), uniform in p and the entire reference
energy interval. The auxiliary extension below n is not used here. -/
theorem energyWeight_le_auxiliaryWeight (n m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hnm : n ≤ m)
    (K : Fock.Configuration m) :
    Froehlich.Fiber.energyWeight (-p) m K ≤ Real.sqrt 3 * weight n e p m K := by
  have hW := weight_ge_one n m e p he.2 K
  have hWsq := weight_sq n m e p he.2 hnm K
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  apply (sq_le_sq₀ (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight (-p) m K))
    (mul_nonneg (Real.sqrt_nonneg 3) (zero_le_one.trans hW))).mp
  rw [Froehlich.Fiber.energyWeight_sq,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [he.2]

end WeakCoupling.Resolvent.Auxiliary
