module

public import WeakCoupling.WeightedEquation.Solution.Equation

/-!
# Eta

Multiplying the bounded solution by the infrared weight gives the correction function
and its almost-everywhere integral equation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Solution

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

def eta (q : Fock.Momentum) : ℝ :=
  Analysis.Measure.omega q*solution e he g hg hs hLower P hP q

theorem eta_aestronglyMeasurable :
    AEStronglyMeasurable (eta e he g hg hs hLower P hP) volume :=
  Analysis.Measure.omega_measurable.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)

theorem eta_bound : ∀ᵐ q ∂volume,
    |eta e he g hg hs hLower P hP q| ≤
      ‖solution e he g hg hs hLower P hP‖*Analysis.Measure.omega q := by
  filter_upwards [WeightedEquation.Operator.linftyReal_ae_norm_le (solution e he g hg hs hLower P hP)] with q hq
  rw [eta,abs_mul,abs_of_nonneg (Analysis.Measure.omega_nonneg q)]
  simpa only [Real.norm_eq_abs,mul_comm] using mul_le_mul_of_nonneg_left hq (Analysis.Measure.omega_nonneg q)

theorem omega_normalizedSource (q : Fock.Momentum) :
    Analysis.Measure.omega q*WeightedEquation.Operator.normalizedSource e he g hg hs P q = Kernel.Regularity.psi e he g hg hs P q := by
  by_cases hq : q = 0
  · subst q
    rw [WeightedEquation.Operator.normalizedSource_zero,Kernel.Regularity.psi_zero,mul_zero]
  · have ho : Analysis.Measure.omega q ≠ 0 := ne_of_gt (lt_min (norm_pos_iff.mpr hq) zero_lt_one)
    rw [WeightedEquation.Operator.normalizedSource,ite_eq_right hq]
    field_simp [ho]

variable (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (hSmall : ‖perturbation e he g hg hs hLower P hP‖ ≤ 1/2)

include hCD hquad hSmall in
theorem solution_equation_ae : ∀ᵐ q ∂volume,
    Threshold.Operator.diagonalMultiplier e he g hg hs q*solution e he g hg hs hLower P hP q+
      g^2*WeightedEquation.Operator.normalizedIntegral e he g hg hs P
        (solution e he g hg hs hLower P hP) q = WeightedEquation.Operator.normalizedSource e he g hg hs P q := by
  let z := solution e he g hg hs hLower P hP
  let M := multiplier e he g hg hs CD hCD hquad
  let L := WeightedEquation.Operator.linftyOperator e he g hg hs P hP
  have hEq := solution_equation e he g hg hs hLower CD hCD hquad P hP hSmall
  filter_upwards [Lp.coeFn_add (M z) (g^2 • L z),Lp.coeFn_smul (g^2) (L z),
    multiplier_ae e he g hg hs CD hCD hquad z,
    WeightedEquation.Operator.linftyOperator_ae e he g hg hs P hP z,WeightedEquation.Operator.linftySource_ae e he g hg hs P hP]
      with q hadd hsmul hm hl hchi
  have h := congrArg (fun f : Lp ℝ ⊤ (volume : Measure Fock.Momentum) => f q) hEq
  change (M z+g^2 • L z) q = _ at h
  rw [hadd,Pi.add_apply,hsmul,Pi.smul_apply,smul_eq_mul,hm,hl,hchi] at h
  exact h

include hCD hquad hSmall in
theorem eta_equation_ae : ∀ᵐ q ∂volume,
    Threshold.Operator.diagonalMultiplier e he g hg hs q*eta e he g hg hs hLower P hP q+
      g^2*WeightedEquation.Operator.etaIntegral e he g hg hs P (eta e he g hg hs hLower P hP) q =
        Kernel.Regularity.psi e he g hg hs P q := by
  filter_upwards [solution_equation_ae e he g hg hs hLower P hP CD hCD hquad hSmall] with q hq
  calc
    _ = Analysis.Measure.omega q*(Threshold.Operator.diagonalMultiplier e he g hg hs q*
        solution e he g hg hs hLower P hP q+
        g^2*WeightedEquation.Operator.normalizedIntegral e he g hg hs P
          (solution e he g hg hs hLower P hP) q) := by
      unfold eta
      rw [WeightedEquation.Operator.etaIntegral_omega_mul]
      ring
    _ = Analysis.Measure.omega q*WeightedEquation.Operator.normalizedSource e he g hg hs P q := congrArg (fun z : ℝ => Analysis.Measure.omega q*z) hq
    _ = _ := omega_normalizedSource e he g hg hs P q

end WeakCoupling.WeightedEquation.Solution
