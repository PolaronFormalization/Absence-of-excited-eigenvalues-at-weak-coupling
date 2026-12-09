module

public import WeakCoupling.WeightedEquation.Regularity.Reflection

/-!
# Even Solution

At zero total momentum, reflection invariance of the integral equation and uniqueness
imply that its bounded solution is even.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Regularity

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)

theorem multiplier_reflection (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad (linftyReflection f) =
      linftyReflection (WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad f) := by
  have hneg := Analysis.Measure.space_negation_preserving.quasiMeasurePreserving.ae
    (WeightedEquation.Solution.multiplier_ae e he g hg hs CD hCD hquad f)
  apply Lp.ext
  filter_upwards [WeightedEquation.Solution.multiplier_ae e he g hg hs CD hCD hquad (linftyReflection f),
    linftyReflection_ae f,linftyReflection_ae (WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad f),
    hneg] with q hm hf hr hneg
  rw [hm,hf,hr,hneg,Threshold.Operator.diagonalMultiplier_even]

theorem operator_zero_reflection (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    WeightedEquation.Solution.operator e he g hg hs CD hCD hquad 0 (by simp) (linftyReflection f) =
      linftyReflection (WeightedEquation.Solution.operator e he g hg hs CD hCD hquad 0 (by simp) f) := by
  change WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad (linftyReflection f)+
      g^2 • WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) (linftyReflection f) =
      linftyReflection (WeightedEquation.Solution.multiplier e he g hg hs CD hCD hquad f+
        g^2 • WeightedEquation.Operator.linftyOperator e he g hg hs 0 (by simp) f)
  rw [multiplier_reflection,linftyOperator_zero_reflection,map_add,map_smul]

variable (hSmall : ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2)

include hCD hquad hSmall in
theorem solution_zero_reflection :
    linftyReflection (WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp)) =
      WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp) := by
  apply WeightedEquation.Solution.solution_unique e he g hg hs hLower CD hCD hquad 0 (by simp) hSmall
  rw [operator_zero_reflection,
    WeightedEquation.Solution.solution_equation e he g hg hs hLower CD hCD hquad 0 (by simp) hSmall,
    linftySource_zero_reflection]

include hCD hquad hSmall in
theorem eta_zero_ae_even :
    ∀ᵐ q ∂volume, WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) (-q) =
      WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q := by
  have hr := linftyReflection_ae (WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp))
  rw [solution_zero_reflection e he g hg hs hLower CD hCD hquad hSmall] at hr
  filter_upwards [hr] with q hq
  simp only [WeightedEquation.Solution.eta,Analysis.Measure.omega,norm_neg]
  rw [hq]

/-- Reflection of the absolutely meaningful raw integral uses only one AE
identity of its fixed input, never a parameter-dependent null-set substitution. -/
theorem etaIntegral_zero_even_of_ae (eta : Fock.Momentum → ℝ)
    (hEven : ∀ᵐ r ∂volume, eta (-r) = eta r) :
    Function.Even (WeightedEquation.Operator.etaIntegral e he g hg hs 0 eta) := by
  intro q
  unfold WeightedEquation.Operator.etaIntegral
  have hchange := Analysis.Measure.space_negation_preserving.integral_comp (MeasurableEquiv.neg Fock.Momentum).measurableEmbedding
    (fun r => Kernel.Regularity.remainderKernel e he g hg hs 0 (-q) r*Analysis.Measure.muDensity 0 r*eta r)
  calc
    _ = ∫ r,Kernel.Regularity.remainderKernel e he g hg hs 0 (-q) (-r)*Analysis.Measure.muDensity 0 (-r)*eta (-r) := hchange.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hEven] with r hr
      have hF := Kernel.Cancellation.remainderKernel_reflection e he g hg hs 0 q r
      simp only [neg_zero] at hF
      simp only [hF,Analysis.Measure.muDensity,add_zero,norm_neg,hr]

include hCD hquad hSmall in
theorem eta_integral_zero_even :
    Function.Even (WeightedEquation.Operator.etaIntegral e he g hg hs 0
      (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp))) :=
  etaIntegral_zero_even_of_ae e he g hg hs _
    (eta_zero_ae_even e he g hg hs hLower CD hCD hquad hSmall)

end WeakCoupling.WeightedEquation.Regularity
