module

public import WeakCoupling.Kernel.Cancellation.Bounds
public import WeakCoupling.Analysis.Measure.SingularWeights

/-!
# Monotonicity

The kernel cancellation estimates and vanishing identities remain valid when their
common constant is enlarged.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.SmallCoupling

/-- Increasing the common constant preserves the kernel estimates and vanishing identities. -/
theorem CancellationBounds_mono (C C' e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hCC : C ≤ C') (h : Kernel.Cancellation.CancellationBounds C e he g hg hs) :
    Kernel.Cancellation.CancellationBounds C' e he g hg hs := by
  refine ⟨?_,h.2⟩
  intro P hP
  obtain ⟨hc,hpsi,hpsid,hF,hFd,hDer⟩ := h.1 P hP
  refine ⟨hc.trans (mul_le_mul_of_nonneg_right hCC (sq_nonneg _)),?_,?_,?_,?_,?_⟩
  · intro q
    exact (hpsi q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (Analysis.Measure.omega_nonneg q))
      (add_nonneg (Analysis.Measure.omega_nonneg q) (norm_nonneg P)))
  · intro q
    exact (hpsid q).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (norm_nonneg P)) (Analysis.Measure.omega_nonneg q))
  · intro q r
    exact (hF q r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (Analysis.Measure.omega_nonneg q)) (Analysis.Measure.omega_nonneg r))
  · intro q r
    exact (hFd q r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (norm_nonneg P))
        (Analysis.Measure.omega_nonneg q)) (Analysis.Measure.omega_nonneg r))
  · intro q r
    exact (hDer q r).trans (mul_le_mul_of_nonneg_right hCC (Analysis.Measure.omega_nonneg r))

/-- The three integral estimates with one numerical constant.
Only the unweighted convolution excludes zero momentum. -/
def IntegralBound (I : ℝ) : Prop :=
  (∀ P : Fock.Momentum, ‖P‖ ≤ 1/4 →
    (Integrable (Analysis.Measure.weightedMuDensity P) volume ∧ (∫ q : Fock.Momentum,Analysis.Measure.weightedMuDensity P q) ≤ I) ∧
    (Integrable (Analysis.Measure.weightedMuDifference P) volume ∧ (∫ q : Fock.Momentum,Analysis.Measure.weightedMuDifference P q) ≤ I*‖P‖)) ∧
  ∀ P : Fock.Momentum, P ≠ 0 →
    Integrable (Analysis.Measure.muDensity P) volume ∧ (∫ q : Fock.Momentum,Analysis.Measure.muDensity P q) ≤ I/‖P‖

theorem IntegralBound_mono (I I' : ℝ) (hII : I ≤ I')
    (h : IntegralBound I) : IntegralBound I' := by
  constructor
  · intro P hP
    obtain ⟨hw,hd⟩ := h.1 P hP
    exact ⟨⟨hw.1,hw.2.trans hII⟩,
      ⟨hd.1,hd.2.trans (mul_le_mul_of_nonneg_right hII (norm_nonneg P))⟩⟩
  · intro P hP
    have hu := h.2 P hP
    exact ⟨hu.1,hu.2.trans (div_le_div_of_nonneg_right hII (norm_nonneg P))⟩

theorem integralConstant_exists : ∃ I : ℝ, 0 < I ∧ IntegralBound I :=
  Analysis.Measure.moving_singularity_estimates

end WeakCoupling.SmallCoupling
