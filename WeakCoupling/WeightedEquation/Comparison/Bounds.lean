module

public import WeakCoupling.WeightedEquation.Comparison.Solutions

/-!
# Weighted Equation — Comparison — Bounds

Weighted solutions at different momenta satisfy a uniform Lipschitz comparison estimate.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Comparison

theorem eta_comparison_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2 →
      ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2 →
      ∀ᵐ q ∂volume,
      |WeightedEquation.Solution.eta e he g hg hs hLower P hP q-
        WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*‖P‖*Analysis.Measure.omega q ∧
      |WeightedEquation.Solution.eta e he g hg hs hLower P hP q| ≤ C*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖) := by
  obtain ⟨CN,hCN,hN⟩ := solution_comparison_uniform
  obtain ⟨CE,hCE,hE⟩ := WeightedEquation.Regularity.eta_zero_quadratic_uniform
  let C := CN+CE
  have hC : 0 < C := add_pos hCN hCE
  have hNC : CN ≤ C := le_add_of_nonneg_right hCE.le
  have hEC : CE ≤ C := le_add_of_nonneg_left hCN.le
  refine ⟨C,hC,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP
  let zP := WeightedEquation.Solution.solution e he g hg hs hLower P hP
  let z0 := WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp)
  have hNorm : ‖zP-z0‖ ≤ CN*‖P‖ := hN e he g hg hs hLower CD hCD hquad hSmall0 P hP hSmallP
  have hQuad := (hE e he g hg hs hLower CD hCD hquad hSmall0).2
  filter_upwards [WeightedEquation.Operator.linftyReal_ae_norm_le (zP-z0),Lp.coeFn_sub zP z0,hQuad] with q hnorm hsub hquadq
  have hDiff : |WeightedEquation.Solution.eta e he g hg hs hLower P hP q-
      WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*‖P‖*Analysis.Measure.omega q := by
    have hScalar : |zP q-z0 q| ≤ CN*‖P‖ := by
      rw [hsub,Pi.sub_apply,Real.norm_eq_abs] at hnorm
      exact hnorm.trans hNorm
    calc
      _ = Analysis.Measure.omega q*|zP q-z0 q| := by
        rw [WeightedEquation.Solution.eta,WeightedEquation.Solution.eta,←mul_sub,abs_mul,abs_of_nonneg (Analysis.Measure.omega_nonneg q)]
      _ ≤ Analysis.Measure.omega q*(CN*‖P‖) := mul_le_mul_of_nonneg_left hScalar (Analysis.Measure.omega_nonneg q)
      _ ≤ C*‖P‖*Analysis.Measure.omega q := by
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNC (norm_nonneg P)) (Analysis.Measure.omega_nonneg q)
        simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  refine ⟨hDiff,?_⟩
  have hQ : |WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*(Analysis.Measure.omega q)^2 :=
    hquadq.trans (mul_le_mul_of_nonneg_right hEC (sq_nonneg _))
  have htri := abs_add_le (WeightedEquation.Solution.eta e he g hg hs hLower P hP q-
    WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q)
    (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q)
  simp only [sub_add_cancel] at htri
  exact htri.trans ((add_le_add hDiff hQ).trans_eq (by ring))

/-- The momentum comparison inequalities for the weighted solutions. -/
def Bounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4), ∀ᵐ q ∂volume,
    |WeightedEquation.Solution.eta e he g hg hs hLower P hP q-
      WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*‖P‖*Analysis.Measure.omega q ∧
    |WeightedEquation.Solution.eta e he g hg hs hLower P hP q| ≤ C*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖)

theorem momentum_comparison : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ _hCD : 0 ≤ CD,
      ∃ _hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      Bounds C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower := by
  obtain ⟨C,hC,hCompare⟩ := eta_comparison_uniform
  obtain ⟨CZ,CD,s,hCZ,hCD,hs,hGround⟩ := WeightedEquation.Solution.ground_smallness
  refine ⟨C,CD,s,hC,hCD,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hLower,hControl⟩ := hGround g hgs
  refine ⟨he,hg,haux,hCD0,hquad,hLower,?_⟩
  intro P hP
  exact hCompare _ he g hg haux hLower CD hCD0 hquad (hControl 0 (by simp)).1 P hP (hControl P hP).1

end WeakCoupling.WeightedEquation.Comparison
