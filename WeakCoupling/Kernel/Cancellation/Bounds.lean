module

public import WeakCoupling.Kernel.Cancellation.ConstantQuadratic
public import WeakCoupling.Kernel.Cancellation.PsiBound
public import WeakCoupling.Kernel.Cancellation.RemainderBound
public import WeakCoupling.Kernel.Cancellation.RemainderDerivatives
public import WeakCoupling.Resolvent.Auxiliary.Construction

/-!
# Kernel — Cancellation — Bounds

The constant, source, and remainder parts of the threshold kernel satisfy uniform
cancellation and finite-difference bounds.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Kernel.Cancellation

def CancellationBounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ P : Fock.Momentum, ‖P‖ ≤ 1/4 →
    |Kernel.Regularity.constant e he g hg hs P-Kernel.Regularity.constant e he g hg hs 0| ≤ C*‖P‖^2 ∧
    (∀ q : Fock.Momentum, |Kernel.Regularity.psi e he g hg hs P q| ≤ C*Analysis.Measure.omega q*(Analysis.Measure.omega q+‖P‖)) ∧
    (∀ q : Fock.Momentum, |Kernel.Regularity.psi e he g hg hs P q-Kernel.Regularity.psi e he g hg hs 0 q| ≤ C*‖P‖*Analysis.Measure.omega q) ∧
    (∀ q r : Fock.Momentum, |Kernel.Regularity.remainderKernel e he g hg hs P q r| ≤ C*Analysis.Measure.omega q*Analysis.Measure.omega r) ∧
    (∀ q r : Fock.Momentum, |Kernel.Regularity.remainderKernel e he g hg hs P q r-Kernel.Regularity.remainderKernel e he g hg hs 0 q r| ≤
      C*‖P‖*Analysis.Measure.omega q*Analysis.Measure.omega r) ∧
    ∀ q r : Fock.Momentum,
      ‖fderiv ℝ (fun p => Kernel.Regularity.remainderKernel e he g hg hs P p r) q‖+
        ‖fderiv ℝ (fderiv ℝ (fun p => Kernel.Regularity.remainderKernel e he g hg hs P p r)) q‖ ≤ C*Analysis.Measure.omega r) ∧
  ∀ P : Fock.Momentum, Kernel.Regularity.psi e he g hg hs P 0 = 0 ∧
    (∀ q : Fock.Momentum, Kernel.Regularity.remainderKernel e he g hg hs P q 0 = 0) ∧
    ∀ r : Fock.Momentum, Kernel.Regularity.remainderKernel e he g hg hs P 0 r = 0

theorem cancellation_bounds_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2), CancellationBounds C e he g hg hs := by
  obtain ⟨A,hA,hAB⟩ := constant_quadratic_uniform
  obtain ⟨B,hB,hBB⟩ := psi_uniform_bound
  obtain ⟨F,hF,hFB⟩ := remainderKernel_uniform_bound
  obtain ⟨D,hD,hDB⟩ := remainderKernel_qDerivatives_uniform
  obtain ⟨T,hT,hTB⟩ := momentumDifferences_uniform
  let C := A+B+F+D+T+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hAC : A ≤ C := by dsimp [C]; linarith
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hFC : F ≤ C := by dsimp [C]; linarith
  have hDC : D ≤ C := by dsimp [C]; linarith
  have hTC : T ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro e he g hg hs
  constructor
  · intro P hP
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact (hAB e he g hg hs P hP).trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg _))
    · intro q
      exact (hBB e he g hg hs P q hP).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (Analysis.Measure.omega_nonneg q))
          (add_nonneg (Analysis.Measure.omega_nonneg q) (norm_nonneg P)))
    · intro q
      exact ((hTB e he g hg hs P hP).1 q).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTC (norm_nonneg P)) (Analysis.Measure.omega_nonneg q))
    · intro q r
      exact (hFB e he g hg hs P q r hP).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFC (Analysis.Measure.omega_nonneg q)) (Analysis.Measure.omega_nonneg r))
    · intro q r
      exact ((hTB e he g hg hs P hP).2 q r).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hTC (norm_nonneg P)) (Analysis.Measure.omega_nonneg q)) (Analysis.Measure.omega_nonneg r))
    · intro q r
      exact (hDB e he g hg hs P q r hP).trans (mul_le_mul_of_nonneg_right hDC (Analysis.Measure.omega_nonneg r))
  · intro P
    exact ⟨Kernel.Regularity.psi_zero e he g hg hs P,remainderKernel_right_zero e he g hg hs P,
      remainderKernel_left_zero e he g hg hs P⟩

theorem cancellation_bounds : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      CancellationBounds C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨C,hC,hB⟩ := cancellation_bounds_uniform
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨C,s,hC,hs,?_⟩
  intro g hgSmall
  obtain ⟨he,hg,hsmall,_⟩ := hGround g hgSmall
  exact ⟨he,hg,hsmall,hB _ he g hg hsmall⟩

end WeakCoupling.Kernel.Cancellation
