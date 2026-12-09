module

public import WeakCoupling.SelfEnergy.HessianBounds
public import WeakCoupling.SelfEnergy.StaticBounded
public import WeakCoupling.SelfEnergy.StaticReflection
public import WeakCoupling.SelfEnergy.Smooth
public import WeakCoupling.Resolvent.Auxiliary.Construction
public import WeakCoupling.Analysis.FiniteDifferences.Even

/-!
# Quadratic momentum variation of the self-energy

The self-energy is even in momentum and has a uniformly bounded Hessian. Taylor's theorem therefore bounds its variation from zero momentum by a constant times the squared momentum norm.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.SelfEnergy

def HessianBounds (C e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ p : Fock.Momentum, (Resolvent.Auxiliary.selfEnergy e p he g hg hs : ℂ) =
    -Symmetry.highFiberSourceLoad g (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hs)) ∧
  Function.Even (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg hs) ∧
  ContDiff ℝ 2 (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg hs) ∧
  (∀ p : Fock.Momentum, ‖fderiv ℝ (fderiv ℝ (fun q : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e q he g hg hs)) p‖ ≤ C*g^2) ∧
  (∀ p : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e p he g hg hs| ≤ C*g^2) ∧
  Resolvent.Auxiliary.selfEnergy e 0 he g hg hs = e ∧
  (∀ p : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e p he g hg hs-e| ≤ C*g^2*‖p‖^2)

theorem hessian_bounds : ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      HessianBounds C (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨CH,hCH,hHessian⟩ := value_hessian_uniform
  obtain ⟨CA,hCA,hAbs⟩ := value_uniform_bound
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  let C := CH+CA+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hHC : CH ≤ C := by dsimp only [C]; linarith
  have hAC : CA ≤ C := by dsimp only [C]; linarith
  refine ⟨C,s,hC,hs,?_⟩
  intro g hg
  obtain ⟨he,hg1,hsmall,hzero⟩ := hGround g hg
  let e := LinearPMap.groundEnergy (hamiltonian g 0)
  have heven : Function.Even (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg1 hsmall) :=
    fun p => value_even e p he g hg1 hsmall
  have hdiff : ContDiff ℝ 2 (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg1 hsmall) :=
    value_contDiff g e he hg1 hsmall
  have hh : ∀ p : Fock.Momentum,
      ‖fderiv ℝ (fderiv ℝ (fun q : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e q he g hg1 hsmall)) p‖ ≤ C*g^2 := by
    intro p
    exact (hHessian g e he hg1 hsmall p).trans (mul_le_mul_of_nonneg_right hHC (sq_nonneg g))
  refine ⟨he,hg1,hsmall,?_,heven,hdiff,hh,?_,hzero,?_⟩
  · intro p
    rw [value_bounded_complex e p he g hg1 hsmall,
      groundSourceEnergy_bounded_pairing e p he g hg1 hsmall]
  · intro p
    exact (hAbs g e p he hg1 hsmall).trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg g))
  · intro p
    have hq := Analysis.FiniteDifferences.even_norm_sub_le_quadratic (fun q : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e q he g hg1 hsmall)
      heven hdiff (C*g^2) hh p
    rw [hzero] at hq
    have hprod : 0 ≤ C*g^2*‖p‖^2 := mul_nonneg (mul_nonneg hC.le (sq_nonneg g)) (sq_nonneg _)
    exact hq.trans (by linarith)

end WeakCoupling.SelfEnergy
