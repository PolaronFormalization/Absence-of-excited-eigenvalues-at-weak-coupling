module

public import WeakCoupling.Resolvent.Auxiliary.Weights

/-!
# Comparing auxiliary and fiber weights

A uniform pointwise inequality bounds the auxiliary weight by the fiber energy weight. The inequality holds on every sector and throughout the reference-energy interval.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Resolvent.Auxiliary

theorem weight_le_energyWeight (n m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (K : Fock.Configuration m) :
    weight n e p m K ≤ Real.sqrt (5/4 : ℝ) * Froehlich.Fiber.energyWeight (-p) m K := by
  apply (sq_le_sq₀ (zero_le_one.trans (weight_ge_one n m e p he.2 K))
    (mul_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight (-p) m K)))).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5/4),Froehlich.Fiber.energyWeight_sq]
  by_cases hnm : n ≤ m
  · rw [weight_sq n m e p he.2 hnm]
    nlinarith [he.1,Froehlich.Fiber.freeSymbol_nonneg (-p) m K,Nat.cast_nonneg (α := ℝ) n]
  · rw [weight_below n m e p (Nat.lt_of_not_ge hnm)]
    nlinarith [Froehlich.Fiber.freeSymbol_nonneg (-p) m K]

end WeakCoupling.Resolvent.Auxiliary
