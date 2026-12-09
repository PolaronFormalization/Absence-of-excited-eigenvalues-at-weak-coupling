module

public import WeakCoupling.WeightedEquation.Operator.Bounds
public import WeakCoupling.Analysis.Operators.Inverse

/-!
# Neumann

The normalized perturbation on ordinary real L∞.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.WeightedEquation.Solution

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- The source's normalized perturbation on ordinary real L-infinity. -/
def perturbation :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (g^2) • (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower).comp
    (WeightedEquation.Operator.linftyOperator e he g hg hs P hP)

def normalizedInverse :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  Analysis.Operators.neumannInverse (-(perturbation e he g hg hs hLower P hP))

variable (hSmall : ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hSmall in
theorem normalizedInverse_spec :
    normalizedInverse e he g hg hs hLower P hP *
      (1+perturbation e he g hg hs hLower P hP) = 1 ∧
    (1+perturbation e he g hg hs hLower P hP) *
      normalizedInverse e he g hg hs hLower P hP = 1 ∧
    ‖normalizedInverse e he g hg hs hLower P hP‖ ≤ 2 := by
  let T := perturbation e he g hg hs hLower P hP
  have hn : ‖-T‖ ≤ (1/2 : ℝ) := (ContinuousLinearMap.opNorm_neg T).trans_le hSmall
  have ht : ‖-T‖ < 1 := hn.trans_lt (by norm_num)
  have hl := Analysis.Operators.neumannInverse_left (-T) ht
  have hr := Analysis.Operators.neumannInverse_right (-T) ht
  have hb := Analysis.Operators.neumannInverse_norm_le (-T) hn (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedInverse,T,sub_neg_eq_add] using hl
  · simpa only [normalizedInverse,T,sub_neg_eq_add] using hr
  · simpa only [normalizedInverse,T,show (1-(1/2 : ℝ))⁻¹=2 by norm_num] using hb

/-- The solution map includes multiplication of the source by m inverse.
Its bound is 8/3, distinct from the normalized inverse's bound 2. -/
def solutionMap :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  (normalizedInverse e he g hg hs hLower P hP).comp
    (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower)

include hSmall in
theorem solutionMap_norm_le :
    ‖solutionMap e he g hg hs hLower P hP‖ ≤ (8/3 : ℝ) := by
  have hN := (normalizedInverse_spec e he g hg hs hLower P hP hSmall).2.2
  have hM := WeightedEquation.Operator.inverseLinftyMultiplier_norm_le e he g hg hs hLower
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hN hM (ContinuousLinearMap.opNorm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num))

def solution : Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  solutionMap e he g hg hs hLower P hP (WeightedEquation.Operator.linftySource e he g hg hs P hP)

include hSmall in
theorem solution_normalized :
    (1+perturbation e he g hg hs hLower P hP)
      (solution e he g hg hs hLower P hP) =
      WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower (WeightedEquation.Operator.linftySource e he g hg hs P hP) := by
  have h := congrArg (fun A : Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) =>
      A (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower (WeightedEquation.Operator.linftySource e he g hg hs P hP)))
    (normalizedInverse_spec e he g hg hs hLower P hP hSmall).2.1
  simpa only [solution,solutionMap,ContinuousLinearMap.comp_apply,
    mul_apply_eq_comp,one_apply_eq_self] using h

end WeakCoupling.WeightedEquation.Solution
