module

public import WeakCoupling.WeightedEquation.Estimates.SourceIntegral
public import WeakCoupling.WeightedEquation.Estimates.HilbertSourceIntegral

/-!
# Inverse Integrals

The scalar inverse responses equal explicit absolutely convergent integrals of the
weighted solution.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (hSmall : ‖WeightedEquation.Solution.perturbation e he g hg hs hLower P hP‖ ≤ 1/2)
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2)

include hSmall hN in
theorem inverse_response :
    WeightedEquation.Hilbert.solutionVector e he g hg hs hLower P hP =
      Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
        (Threshold.Operator.sourceVector e he g hg hs P hP) := by
  exact WeightedEquation.Hilbert.vector_eq_inverse e he g hg hs CD hCD hquad P hP
    (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖ (norm_nonneg _)
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_equation_ae e he g hg hs hLower P hP CD hCD hquad hSmall) hN

include hSmall hN in
/-- The N formula, including P=0 and g=0, with a absolute integral. -/
theorem n_integral :
    Integrable (fun q : Fock.Momentum => Kernel.Regularity.psi e he g hg hs P q*
      WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) volume ∧
    n e he g hg hs CD hCD hquad P hP =
      g^2*(∫ q : Fock.Momentum,Kernel.Regularity.psi e he g hg hs P q*
        WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) := by
  have hi := source_product_integrable e he g hg hs P hP
    (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)
  have hp := source_inner_vector_integral e he g hg hs P hP
    (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)
  change ⟪Threshold.Operator.sourceVector e he g hg hs P hP,
    WeightedEquation.Hilbert.solutionVector e he g hg hs hLower P hP⟫_ℂ = _ at hp
  rw [inverse_response e he g hg hs hLower CD hCD hquad P hP hSmall hN] at hp
  refine ⟨hi,?_⟩
  exact congrArg Complex.re hp

include hSmall hN in
/-- The U formula uses tP only at nonzero P; no division by g is used. -/
theorem u_integral (hP0 : P ≠ 0) :
    Integrable (fun q : Fock.Momentum => WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) volume ∧
    u e he g hg hs CD hCD hquad P hP hP0 =
      ((g^2*(∫ q : Fock.Momentum,WeightedEquation.Solution.eta e he g hg hs hLower P hP q*Analysis.Measure.muDensity P q) : ℝ) : ℂ) := by
  have hi := eta_mu_integrable P hP0
    (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖ (norm_nonneg _)
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)
  have hp := vector_inner_translatedSource_integral g P hP hP0
    (WeightedEquation.Solution.eta e he g hg hs hLower P hP)
    (WeightedEquation.Solution.eta_aestronglyMeasurable e he g hg hs hLower P hP)
    ‖WeightedEquation.Solution.solution e he g hg hs hLower P hP‖
    (WeightedEquation.Solution.eta_bound e he g hg hs hLower P hP)
  change ⟪WeightedEquation.Hilbert.solutionVector e he g hg hs hLower P hP,
    Threshold.Form.translatedHilbertSource g P hP0⟫_ℂ = _ at hp
  rw [inverse_response e he g hg hs hLower CD hCD hquad P hP hSmall hN] at hp
  have hAdj := (Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP).adjoint_inner_left
    (Threshold.Form.translatedHilbertSource g P hP0) (Threshold.Operator.sourceVector e he g hg hs P hP)
  rw [Threshold.Operator.hilbertInverse_isSelfAdjoint e he g hg hs CD hCD hquad P hP hN] at hAdj
  exact ⟨hi,hAdj.symm.trans hp⟩

include hSmall hN in
theorem u_real (hP0 : P ≠ 0) :
    (starRingEnd ℂ) (u e he g hg hs CD hCD hquad P hP hP0) =
      u e he g hg hs CD hCD hquad P hP hP0 := by
  rw [(u_integral e he g hg hs hLower CD hCD hquad P hP hSmall hN hP0).2]
  exact Complex.conj_ofReal _

end WeakCoupling.WeightedEquation.Estimates
