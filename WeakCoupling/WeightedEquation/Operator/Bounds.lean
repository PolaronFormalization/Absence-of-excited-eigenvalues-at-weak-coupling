module

public import WeakCoupling.WeightedEquation.Operator.EtaIntegral
public import WeakCoupling.WeightedEquation.Operator.InverseMultiplier

/-!
# Weighted Equation — Operator — Construction

A weighted kernel defines a bounded operator on real L∞, with a uniform norm estimate
and a well-defined representative integral.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

/-- The source's division-outside-the-integral representative. -/
def normalizedIntegralFormula (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P : Fock.Momentum) (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum) : ℝ :=
  if q = 0 then 0 else (Analysis.Measure.omega q)⁻¹*
    ∫ r, Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*Analysis.Measure.omega r*f r

theorem normalizedIntegral_eq_formula
    (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum)
    (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    normalizedIntegral e he g hg hs P f = normalizedIntegralFormula e he g hg hs P f := by
  funext q
  by_cases hq : q = 0
  · subst q
    simp [normalizedIntegral,normalizedKernel,normalizedIntegralFormula]
  · unfold normalizedIntegral normalizedIntegralFormula
    rw [ite_eq_right hq,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun r => by
      simp only [normalizedKernel,ite_eq_right hq,div_eq_mul_inv]
      ring)

/-- Raw zero prescriptions are separated from the AE representatives of
operators and source vectors in the existing L-infinity quotient. -/
def Bounds (CW e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  (∀ (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
    ‖linftyOperator e he g hg hs P hP‖ ≤ CW ∧
    (∀ f : Lp ℝ ⊤ (volume : Measure Fock.Momentum),
      linftyOperator e he g hg hs P hP f =ᵐ[volume]
        normalizedIntegralFormula e he g hg hs P f) ∧
    (∀ f : Lp ℝ ⊤ (volume : Measure Fock.Momentum), normalizedIntegralFormula e he g hg hs P f 0 = 0) ∧
    ‖linftySource e he g hg hs P hP‖ ≤ CW ∧
    (linftySource e he g hg hs P hP =ᵐ[volume] normalizedSource e he g hg hs P) ∧
    normalizedSource e he g hg hs P 0 = 0) ∧
  ‖inverseLinftyMultiplier e he g hg hs hLower‖ ≤ (4/3 : ℝ) ∧
  ∀ f : Lp ℝ ⊤ (volume : Measure Fock.Momentum),
    inverseLinftyMultiplier e he g hg hs hLower f =ᵐ[volume]
      (fun q => (Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹*f q)

private theorem operator_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q),
      Bounds CW e he g hg hs hLower := by
  obtain ⟨A,hA,hOp⟩ := linftyOperator_norm_uniform
  obtain ⟨B,hB,hSource⟩ := linftySource_norm_uniform
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro e he g hg hs hLower
  constructor
  · intro P hP
    refine ⟨(hOp e he g hg hs P hP).trans (le_add_of_nonneg_right hB.le),?_,?_,
      (hSource e he g hg hs P hP).trans (le_add_of_nonneg_left hA.le),
      linftySource_ae e he g hg hs P hP,normalizedSource_zero e he g hg hs P⟩
    · intro f
      rw [←normalizedIntegral_eq_formula e he g hg hs P f]
      exact linftyOperator_ae e he g hg hs P hP f
    · intro f
      simp [normalizedIntegralFormula]
  · exact ⟨inverseLinftyMultiplier_norm_le e he g hg hs hLower,
      inverseLinftyMultiplier_ae e he g hg hs hLower⟩

/-- The weighted integral equation in the unnormalized eta convention. -/
def Estimates (CW e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  Bounds CW e he g hg hs hLower ∧
  (∀ (P : Fock.Momentum), ‖P‖ ≤ 1/4 → ∀ (M : ℝ), 0 ≤ M → ∀ eta : Fock.Momentum → ℝ,
    AEStronglyMeasurable eta volume → (∀ᵐ r ∂volume, |eta r| ≤ M*Analysis.Measure.omega r) → ∀ q,
    Integrable (fun r => Kernel.Regularity.remainderKernel e he g hg hs P q r*Analysis.Measure.muDensity P r*eta r) volume ∧
      ‖etaIntegral e he g hg hs P eta q‖ ≤ CW*M*Analysis.Measure.omega q) ∧
  (∀ (P : Fock.Momentum) (eta : Fock.Momentum → ℝ), etaIntegral e he g hg hs P eta 0 = 0) ∧
  ∀ (P : Fock.Momentum) (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) (q : Fock.Momentum),
    etaIntegral e he g hg hs P (fun r => Analysis.Measure.omega r*f r) q =
      Analysis.Measure.omega q*normalizedIntegralFormula e he g hg hs P f q

theorem operator_bounds_uniform : ∃ CW : ℝ, 0 < CW ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q),
      Estimates CW e he g hg hs hLower := by
  obtain ⟨A,hA,hOp⟩ := operator_uniform
  obtain ⟨B,hB,hEta⟩ := etaIntegral_uniform
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro e he g hg hs hLower
  have hOld := hOp e he g hg hs hLower
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · intro P hP
      rcases hOld.1 P hP with ⟨hn,ha,hz,hchi,hca,hcz⟩
      exact ⟨hn.trans (le_add_of_nonneg_right hB.le),ha,hz,
        hchi.trans (le_add_of_nonneg_right hB.le),hca,hcz⟩
    · exact hOld.2
  · intro P hP M hM eta hm hb q
    rcases hEta e he g hg hs P hP M hM eta hm hb q with ⟨hi,hn⟩
    exact ⟨hi,hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hM) (Analysis.Measure.omega_nonneg q))⟩
  · exact etaIntegral_zero e he g hg hs
  · intro P f q
    rw [←normalizedIntegral_eq_formula e he g hg hs P f]
    exact etaIntegral_omega_mul e he g hg hs P f q

/-- The weighted integral equation at the zero-momentum ground energy. The multiplier lower
bound is an internally constructed output, not a desired operator premise. -/
theorem operator_bounds : ∃ CW s : ℝ, 0 < CW ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤
        Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      Estimates CW (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower := by
  obtain ⟨CW,hCW,hW⟩ := operator_bounds_uniform
  obtain ⟨s,hs,hGround⟩ := inverseLinftyMultiplier_ground
  refine ⟨CW,s,hCW,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hLower,hNorm⟩ := hGround g hgs
  exact ⟨he,hg,haux,hLower,hW _ he g hg haux hLower⟩

end WeakCoupling.WeightedEquation.Operator
