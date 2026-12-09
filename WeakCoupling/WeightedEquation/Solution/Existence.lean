module

public import WeakCoupling.WeightedEquation.Solution.PointwiseBound

/-!
# Weighted Equation — Solution — Existence

The weighted integral equation has a unique bounded solution obtained by a Neumann
inverse. Its representative satisfies the integral equation pointwise.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Solution

/-- The quotient solution and its integral-defined representative.
All pointwise assertions concern etaPrime, never a chosen Lp representative. -/
def Properties (C CD e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  ∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2 ∧
    (normalizedInverse e he g hg hs hLower P hP *
      (1+perturbation e he g hg hs hLower P hP) = 1) ∧
    ((1+perturbation e he g hg hs hLower P hP) *
      normalizedInverse e he g hg hs hLower P hP = 1) ∧
    ‖normalizedInverse e he g hg hs hLower P hP‖ ≤ 2 ∧
    ‖solutionMap e he g hg hs hLower P hP‖ ≤ (8/3 : ℝ) ∧
    operator e he g hg hs CD hCD hquad P hP
      (solution e he g hg hs hLower P hP) = WeightedEquation.Operator.linftySource e he g hg hs P hP ∧
    (∀ z : Lp ℝ ⊤ (volume : Measure Fock.Momentum),
      operator e he g hg hs CD hCD hquad P hP z = WeightedEquation.Operator.linftySource e he g hg hs P hP →
      z = solution e he g hg hs hLower P hP) ∧
    ‖solution e he g hg hs hLower P hP‖ ≤ C ∧
    (∀ᵐ q ∂volume, |eta e he g hg hs hLower P hP q| ≤ C*Analysis.Measure.omega q) ∧
    (∀ᵐ q ∂volume,
      Threshold.Operator.diagonalMultiplier e he g hg hs q*eta e he g hg hs hLower P hP q+
        g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P (eta e he g hg hs hLower P hP) q =
          Kernel.Regularity.psi e he g hg hs P q) ∧
    AEStronglyMeasurable (etaPrime e he g hg hs P hLower hP) volume ∧
    (etaPrime e he g hg hs P hLower hP =ᵐ[volume]
      eta e he g hg hs hLower P hP) ∧
    etaPrime e he g hg hs P hLower hP 0 = 0 ∧
    ∀ q : Fock.Momentum,
      |etaPrime e he g hg hs P hLower hP q| ≤ C*Analysis.Measure.omega q ∧
      WeightedEquation.Operator.etaIntegral e he g hg hs P (etaPrime e he g hg hs P hLower hP) q =
        WeightedEquation.Operator.etaIntegral e he g hg hs P (eta e he g hg hs hLower P hP) q ∧
      Threshold.Operator.diagonalMultiplier e he g hg hs q*etaPrime e he g hg hs P hLower hP q+
        g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P (etaPrime e he g hg hs P hLower hP) q =
          Kernel.Regularity.psi e he g hg hs P q

theorem exists_solution : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hCD : 0 ≤ CD,
      ∃ hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤
          CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier
        (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      Properties C CD (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hCD hquad hLower := by
  obtain ⟨CZ,CD,s,hCZ,hCD,hs,hGround⟩ := ground_smallness
  obtain ⟨CE,hCE,hPrime⟩ := etaPrime_bound_uniform
  refine ⟨CZ+CE,CD,s,add_pos hCZ hCE,hCD,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hLower,hControl⟩ := hGround g hgs
  refine ⟨he,hg,haux,hCD0,hquad,hLower,?_⟩
  intro P hP
  obtain ⟨hSmall,hZ⟩ := hControl P hP
  have hN := normalizedInverse_spec _ he g hg haux hLower P hP hSmall
  have hNorm : ‖solution _ he g hg haux hLower P hP‖ ≤ CZ+CE :=
    hZ.trans (le_add_of_nonneg_right hCE.le)
  have hEta : ∀ᵐ q ∂volume,
      |eta _ he g hg haux hLower P hP q| ≤ (CZ+CE)*Analysis.Measure.omega q := by
    filter_upwards [eta_bound _ he g hg haux hLower P hP] with q hq
    exact hq.trans (mul_le_mul_of_nonneg_right hNorm (Analysis.Measure.omega_nonneg q))
  refine ⟨hSmall,hN.1,hN.2.1,hN.2.2,
    solutionMap_norm_le _ he g hg haux hLower P hP hSmall,
    solution_equation _ he g hg haux hLower CD hCD0 hquad P hP hSmall,
    solution_unique _ he g hg haux hLower CD hCD0 hquad P hP hSmall,
    hNorm,hEta,eta_equation_ae _ he g hg haux hLower P hP CD hCD0 hquad hSmall,
    etaPrime_aestronglyMeasurable _ he g hg haux P hLower hP,
    etaPrime_ae _ he g hg haux P hLower hP CD hCD0 hquad hSmall,
    etaPrime_zero _ he g hg haux P hLower hP,?_⟩
  intro q
  exact ⟨(hPrime _ he g hg haux hLower P hP hSmall q).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCZ.le) (Analysis.Measure.omega_nonneg q)),
    etaPrime_integral_eq _ he g hg haux P hLower hP CD hCD0 hquad hSmall q,
    etaPrime_equation _ he g hg haux P hLower hP CD hCD0 hquad hSmall q⟩

end WeakCoupling.WeightedEquation.Solution
