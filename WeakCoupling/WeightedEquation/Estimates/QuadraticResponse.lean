module

public import WeakCoupling.WeightedEquation.Estimates.Basic

/-!
# Quadratic Response

The nonzero-momentum source has squared norm proportional to 1/|P|.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.WeightedEquation.Estimates

/-- The nonzero-momentum source has squared norm proportional to 1/|P|. -/
theorem translatedHilbertSource_norm_sq (g : ℝ) (P : Fock.Momentum) (hP0 : P ≠ 0) :
    ‖Threshold.Form.translatedHilbertSource g P hP0‖^2 = g^2*(∫ q : Fock.Momentum,Analysis.Measure.muDensity P q) := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ q : Fock.Momentum,g^2*Analysis.Measure.muDensity P q := by
      apply integral_congr_ae
      filter_upwards [Threshold.Form.translatedHilbertSource_ae g P hP0] with q hq
      rw [hq]
      simp only [Analysis.Measure.thresholdSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        mul_pow,sq_abs,Analysis.Measure.wDensity_sq]
    _ = _ := integral_const_mul _ _

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (hN : ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2)

include hN in
theorem t_bound_norm (hP0 : P ≠ 0) :
    0 ≤ t e he g hg hs CD hCD hquad P hP hP0 ∧
    t e he g hg hs CD hCD hquad P hP hP0 ≤
      2*‖Threshold.Form.translatedHilbertSource g P hP0‖^2 := by
  let B := Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP
  let R := Threshold.Operator.hilbertInverse e he g hg hs CD hCD hquad P hP
  let t := Threshold.Form.translatedHilbertSource g P hP0
  have hInv := Threshold.Operator.hilbertInverse_spec e he g hg hs CD hCD hquad P hP hN
  have hBR (z : Fock.OneParticleSpace) : B (R z) = z := by
    have h := congrArg (fun A : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace => A z) hInv.2.1
    simpa only [mul_apply_eq_comp,one_apply_eq_self] using h
  have hPos (v : Fock.OneParticleSpace) : 0 ≤ (⟪v,B v⟫_ℂ).re :=
    (div_nonneg (sq_nonneg ‖v‖) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (Threshold.Operator.hilbertOperator_quadratic_lower e he g hg hs CD hCD hquad P hP hN v)
  constructor
  · exact Analysis.Operators.inverse_nonnegative B R
      (Threshold.Operator.hilbertOperator_isSelfAdjoint e he g hg hs CD hCD hquad P hP) hBR hPos t
  · have hRt : ‖R t‖ ≤ 2*‖t‖ := (R.le_opNorm t).trans
      (mul_le_mul_of_nonneg_right hInv.2.2 (norm_nonneg t))
    have h := (re_inner_le_norm (𝕜 := ℂ) t (R t)).trans
      (mul_le_mul_of_nonneg_left hRt (norm_nonneg t))
    exact h.trans_eq (by ring)

/-- The source's T estimate retains the exact single inverse momentum power. -/
theorem t_uniform : ∃ CT : ℝ, 0 < CT ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
      (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4),
      ‖Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP-1‖ ≤ 1/2 →
      ∀ hP0 : P ≠ 0,
      0 ≤ t e he g hg hs CD hCD hquad P hP hP0 ∧
      t e he g hg hs CD hCD hquad P hP hP0 ≤ CT*g^2/‖P‖ := by
  obtain ⟨CI,hCI,hWeighted,hMu⟩ := Analysis.Measure.moving_singularity_estimates
  refine ⟨2*CI,mul_pos (by norm_num) hCI,?_⟩
  intro e he g hg hs CD hCD hquad P hP hN hP0
  have ht := t_bound_norm e he g hg hs CD hCD hquad P hP hN hP0
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [translatedHilbertSource_norm_sq]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hMu P hP0).2 (sq_nonneg g)) (by norm_num : (0 : ℝ) ≤ 2)
  exact h.trans_eq (by simp only [div_eq_mul_inv]; ring)

end WeakCoupling.WeightedEquation.Estimates
