module

public import WeakCoupling.WeightedEquation.Solution.Neumann
public import WeakCoupling.Threshold.Operator.Bounds

/-!
# Weighted Equation — Solution — Uniform

Uniform bounds on the normalized perturbation and its solution give a common small-
coupling range for the weighted equation.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.WeightedEquation.Solution

theorem perturbation_norm_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖perturbation e he g hg hs hLower P hP‖ ≤ C*g^2 := by
  obtain ⟨A,hA,hOp⟩ := WeightedEquation.Operator.linftyOperator_norm_uniform
  refine ⟨(4/3 : ℝ)*A,by positivity,?_⟩
  intro e he g hg hs hLower P hP
  have hN := ContinuousLinearMap.opNorm_comp_le
    (WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower) (WeightedEquation.Operator.linftyOperator e he g hg hs P hP)
  have hNM : ‖(WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower).comp
      (WeightedEquation.Operator.linftyOperator e he g hg hs P hP)‖ ≤ (4/3 : ℝ)*A := hN.trans
    (mul_le_mul (WeightedEquation.Operator.inverseLinftyMultiplier_norm_le e he g hg hs hLower)
      (hOp e he g hg hs P hP) (ContinuousLinearMap.opNorm_nonneg _) (by norm_num))
  have h := ContinuousLinearMap.opNorm_smul_le (g^2)
    ((WeightedEquation.Operator.inverseLinftyMultiplier e he g hg hs hLower).comp (WeightedEquation.Operator.linftyOperator e he g hg hs P hP))
  have h' := h.trans (mul_le_mul_of_nonneg_left hNM (norm_nonneg (g^2)))
  simpa only [perturbation,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g),mul_comm] using h'

theorem solution_norm_uniform : ∃ CZ : ℝ, 0 < CZ ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2 →
      ‖solution e he g hg hs hLower P hP‖ ≤ CZ := by
  obtain ⟨B,hB,hSource⟩ := WeightedEquation.Operator.linftySource_norm_uniform
  refine ⟨(8/3 : ℝ)*B,by positivity,?_⟩
  intro e he g hg hs hLower P hP hSmall
  exact ((solutionMap e he g hg hs hLower P hP).le_opNorm
    (WeightedEquation.Operator.linftySource e he g hg hs P hP)).trans
    (mul_le_mul (solutionMap_norm_le e he g hg hs hLower P hP hSmall)
      (hSource e he g hg hs P hP) (norm_nonneg _) (by norm_num))

/-- Ground-state estimates and perturbative smallness are constructed
uniformly before coupling and all closed-quarter momenta. -/
theorem ground_smallness : ∃ CZ CD s : ℝ, 0 < CZ ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ _hCD : 0 ≤ CD,
      ∃ _hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤
          CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier
        (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
        ‖perturbation (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower P hP‖ ≤ 1/2 ∧
        ‖solution (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower P hP‖ ≤ CZ := by
  obtain ⟨C,hC,hT⟩ := perturbation_norm_uniform
  obtain ⟨CZ,hCZ,hZ⟩ := solution_norm_uniform
  obtain ⟨CO,CD,sO,hCO,hCD,hsO,hGround⟩ := Threshold.Operator.bounds
  obtain ⟨a,ha,haC⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) C
  refine ⟨CZ,CD,min sO a,hCZ,hCD,lt_min hsO ha,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hOP⟩ := hGround g (hgs.trans_le (min_le_left _ _))
  have hLower := hOP.2.2.2.2.1
  refine ⟨he,hg,haux,hCD0,hquad,hLower,?_⟩
  have hsq : g^2 ≤ |g| := by nlinarith [abs_nonneg g,sq_abs g]
  have hSmall : C*g^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hsq hC.le).trans
      ((mul_le_mul_of_nonneg_left (hgs.trans_le (min_le_right _ _)).le hC.le).trans haC.le)
  intro P hP
  have ht := (hT _ he g hg haux hLower P hP).trans hSmall
  exact ⟨ht,hZ _ he g hg haux hLower P hP ht⟩

end WeakCoupling.WeightedEquation.Solution
