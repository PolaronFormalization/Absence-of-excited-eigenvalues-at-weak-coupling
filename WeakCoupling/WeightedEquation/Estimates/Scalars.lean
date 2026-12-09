module

public import WeakCoupling.WeightedEquation.Estimates.LinearResponse
public import WeakCoupling.WeightedEquation.Estimates.SourceComparison
public import WeakCoupling.WeightedEquation.Estimates.QuadraticResponse

/-!
# Weighted Equation — Estimates — Scalars

The linear, quadratic, and source inverse responses satisfy the bounds needed for
threshold positivity.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

/-- Scalar formulas and all three source estimates; t occurs only at nonzero P. -/
def ScalarEstimates (CU CT CN CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2) : Prop :=
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2) ∧
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    (n e he g hg hs CD hCD hquad P hP : ℂ) =
      ⟪Threshold.Operator.sourceVector e he g hg hs P hP,
        Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
          (Threshold.Operator.sourceVector e he g hg hs P hP)⟫_ℂ ∧
    Integrable (fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs P q*
      WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) volume ∧
    n e he g hg hs CD hCD hquad P hP =
      g^2*(∫ q : Fock.Momentum,Kernel.Regularity.psi e he g hg hs P q*
        WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q)) ∧
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    |n e he g hg hs CD hCD hquad P hP-
      n e he g hg hs CD hCD hquad 0 (by simp)| ≤ CN*g^2*‖P‖) ∧
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (hP0 : P ≠ 0),
    (Integrable (fun q : Fock.Momentum => WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) volume ∧
      u e he g hg hs CD hCD hquad P hP hP0 =
        ((g^2*(∫ q : Fock.Momentum,WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) : ℝ) : ℂ)) ∧
    (starRingEnd ℂ) (u e he g hg hs CD hCD hquad P hP hP0) =
      u e he g hg hs CD hCD hquad P hP hP0 ∧
    ‖u e he g hg hs CD hCD hquad P hP hP0‖ ≤ CU*g^2 ∧
    (t e he g hg hs CD hCD hquad P hP hP0 : ℂ) =
      ⟪Threshold.Form.translatedHilbertSource g P hP0,
        Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP (Threshold.Form.translatedHilbertSource g P hP0)⟫_ℂ ∧
    0 ≤ t e he g hg hs CD hCD hquad P hP hP0 ∧
    t e he g hg hs CD hCD hquad P hP hP0 ≤ CT*g^2/‖P‖

/-- Uniform constants are selected before all signed couplings and closed-quarter momenta. -/
theorem scalar_estimates : ∃ CU CT CN C CD s : ℝ,
    0 < CU ∧ 0 < CT ∧ 0 < CN ∧ 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      WeightedEquation.Solution.Properties C CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad hLower ∧
      ScalarEstimates CU CT CN CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower hCD hquad := by
  obtain ⟨CU,hCU,hU⟩ := u_uniform
  obtain ⟨CT,hCT,hT⟩ := t_uniform
  obtain ⟨CN,hCN,hNCompare⟩ := n_comparison_uniform
  obtain ⟨C,CD,sW,hC,hCD,hsW,hGround⟩ := WeightedEquation.Hilbert.identification
  obtain ⟨CK,hCK,hDist⟩ := Threshold.Operator.hilbertOperator_distance_uniform
  obtain ⟨a,ha,haD⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1/2) (CD+CK)
  refine ⟨CU,CT,CN,C,CD,min sW a,hCU,hCT,hCN,hC,hCD,lt_min hsW ha,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hLower,hRef,_⟩ := hGround g (hgs.trans_le (min_le_left _ _))
  have hsq : g^2 ≤ |g| := by nlinarith [abs_nonneg g,sq_abs g]
  have hTiny : (CD+CK)*g^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left hsq (add_pos hCD hCK).le).trans
      ((mul_le_mul_of_nonneg_left (hgs.trans_le (min_le_right _ _)).le (add_pos hCD hCK).le).trans haD.le)
  have hN (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
      ‖Threshold.Operator.hilbertOperator _ he g hg haux CD hCD0 hquad P hP-1‖ ≤ 1/2 :=
    (hDist _ he g hg haux CD hCD0 hquad P hP).trans hTiny
  have hSmall0 := (hRef 0 (by simp)).1
  refine ⟨he,hg,haux,hCD0,hquad,hLower,hRef,hN,?_,?_,?_⟩
  · intro P hP
    exact ⟨n_ofReal _ he g hg haux CD hCD0 hquad P hP (hN P hP),
      n_integral _ he g hg haux hLower CD hCD0 hquad P hP (hRef P hP).1 (hN P hP)⟩
  · intro P hP
    exact hNCompare _ he g hg haux hLower CD hCD0 hquad hSmall0 (hN 0 (by simp)) P hP
      (hRef P hP).1 (hN P hP)
  · intro P hP hP0
    exact ⟨u_integral _ he g hg haux hLower CD hCD0 hquad P hP (hRef P hP).1 (hN P hP) hP0,
      u_real _ he g hg haux hLower CD hCD0 hquad P hP (hRef P hP).1 (hN P hP) hP0,
      hU _ he g hg haux hLower CD hCD0 hquad hSmall0 P hP (hRef P hP).1 (hN P hP) hP0,
      t_ofReal _ he g hg haux CD hCD0 hquad P hP (hN P hP) hP0,
      hT _ he g hg haux CD hCD0 hquad P hP (hN P hP) hP0⟩

end WeakCoupling.WeightedEquation.Estimates
