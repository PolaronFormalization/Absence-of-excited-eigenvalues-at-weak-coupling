module

public import WeakCoupling.WeightedEquation.Regularity.IntegralQuadratic

/-!
# Quadratic

Reflection symmetry and second-difference estimates imply quadratic vanishing of the
zero-momentum weighted correction.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Regularity

theorem eta_zero_quadratic_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)
      (CD : ℝ) (hCD : 0 ≤ CD)
      (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2),
      ‖WeightedEquation.Solution.perturbation e he g hg hs hLower 0 (by simp)‖ ≤ 1/2 →
      (∀ q, |WeightedEquation.Solution.etaPrime e he g hg hs 0 hLower (by simp) q| ≤ C*(Analysis.Measure.omega q)^2) ∧
      ∀ᵐ q ∂volume, |WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*(Analysis.Measure.omega q)^2 := by
  obtain ⟨CP,hCP,hPsi⟩ := Kernel.Cancellation.psi_zero_quadratic_uniform
  obtain ⟨CJ,hCJ,hJ⟩ := eta_integral_zero_quadratic
  refine ⟨(4/3 : ℝ)*(CP+CJ),by positivity,?_⟩
  intro e he g hg hs hLower CD hCD hquad hSmall
  have hgSq : g^2 ≤ (1 : ℝ) := by nlinarith [abs_nonneg g,sq_abs g]
  have hPrime (q : Fock.Momentum) : |WeightedEquation.Solution.etaPrime e he g hg hs 0 hLower (by simp) q| ≤
      ((4/3 : ℝ)*(CP+CJ))*(Analysis.Measure.omega q)^2 := by
    have hI := hJ e he g hg hs hLower CD hCD hquad hSmall q
    have hInner : |Kernel.Regularity.psi e he g hg hs 0 q-g^2*WeightedEquation.Operator.etaIntegral e he g hg hs 0
        (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) q| ≤ (CP+CJ)*(Analysis.Measure.omega q)^2 := by
      have hi : g^2*|WeightedEquation.Operator.etaIntegral e he g hg hs 0
          (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) q| ≤ CJ*(Analysis.Measure.omega q)^2 := by
        have h := mul_le_mul hgSq hI (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa only [one_mul] using h
      have ht := abs_sub_le (Kernel.Regularity.psi e he g hg hs 0 q) 0
        (g^2*WeightedEquation.Operator.etaIntegral e he g hg hs 0 (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) q)
      simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (sq_nonneg g)] at ht
      exact ht.trans ((add_le_add (hPsi e he g hg hs q) hi).trans_eq (by ring))
    have hInv : |(Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹| ≤ (4/3 : ℝ) :=
      WeightedEquation.Operator.inverseMultiplierCoefficient_bound e he g hg hs hLower q
    unfold WeightedEquation.Solution.etaPrime
    rw [abs_mul]
    have h := mul_le_mul hInv hInner (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4/3)
    simpa only [mul_assoc] using h
  refine ⟨hPrime,?_⟩
  filter_upwards [WeightedEquation.Solution.etaPrime_ae e he g hg hs 0 hLower (by simp) CD hCD hquad hSmall] with q hq
  rw [←hq]
  exact hPrime q

/-- Zero-momentum solution and raw integral; no regularity is claimed
for a chosen L-infinity representative or the multiplier at zero. -/
def QuadraticBounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q) : Prop :=
  linftyReflection (WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp)) =
    WeightedEquation.Solution.solution e he g hg hs hLower 0 (by simp) ∧
  (∀ᵐ q ∂volume, WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) (-q) =
    WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q) ∧
  Function.Even (WeightedEquation.Operator.etaIntegral e he g hg hs 0 (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp))) ∧
  WeightedEquation.Operator.etaIntegral e he g hg hs 0 (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) 0 = 0 ∧
  (∀ q, |WeightedEquation.Operator.etaIntegral e he g hg hs 0 (WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp)) q| ≤ C*(Analysis.Measure.omega q)^2) ∧
  (∀ q, |WeightedEquation.Solution.etaPrime e he g hg hs 0 hLower (by simp) q| ≤ C*(Analysis.Measure.omega q)^2) ∧
  ∀ᵐ q ∂volume, |WeightedEquation.Solution.eta e he g hg hs hLower 0 (by simp) q| ≤ C*(Analysis.Measure.omega q)^2

theorem quadratic_vanishing : ∃ C CD s : ℝ, 0 < C ∧ 0 < CD ∧ 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ _hCD : 0 ≤ CD,
      ∃ _hquad : ∀ q : Fock.Momentum,
        |Resolvent.Auxiliary.selfEnergy (LinearPMap.groundEnergy (hamiltonian g 0)) q he g hg hs-LinearPMap.groundEnergy (hamiltonian g 0)| ≤ CD*g^2*‖q‖^2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      QuadraticBounds C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower := by
  obtain ⟨CE,hCE,hEta⟩ := eta_zero_quadratic_uniform
  obtain ⟨CJ,hCJ,hJ⟩ := eta_integral_zero_quadratic
  obtain ⟨CZ,CD,s,hCZ,hCD,hs,hGround⟩ := WeightedEquation.Solution.ground_smallness
  refine ⟨CE+CJ,CD,s,add_pos hCE hCJ,hCD,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hLower,hControl⟩ := hGround g hgs
  have hSmall := (hControl 0 (by simp)).1
  obtain ⟨hp,ha⟩ := hEta _ he g hg haux hLower CD hCD0 hquad hSmall
  refine ⟨he,hg,haux,hCD0,hquad,hLower,
    solution_zero_reflection _ he g hg haux hLower CD hCD0 hquad hSmall,
    eta_zero_ae_even _ he g hg haux hLower CD hCD0 hquad hSmall,
    eta_integral_zero_even _ he g hg haux hLower CD hCD0 hquad hSmall,
    WeightedEquation.Operator.etaIntegral_zero _ he g hg haux 0 _,?_,?_,?_⟩
  · intro q
    exact (hJ _ he g hg haux hLower CD hCD0 hquad hSmall q).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCE.le) (sq_nonneg _))
  · intro q
    exact (hp q).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCJ.le) (sq_nonneg _))
  · filter_upwards [ha] with q hq
    exact hq.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCJ.le) (sq_nonneg _))

end WeakCoupling.WeightedEquation.Regularity
