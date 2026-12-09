module

public import WeakCoupling.SelfEnergy.StaticBounded
public import WeakCoupling.Resolvent.Regularity.SourceDerivativesComposition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness of the self-energy

The bounded resolvent-source formula makes the self-energy twice continuously differentiable in momentum on the required parameter region.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.SelfEnergy

open scoped InnerProductSpace
local instance smoothHighGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance smoothHighReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance smoothHighModule : Module ℝ (Hamiltonian.HighSectorSpace 1) := smoothHighReal.toModule
local instance smoothHighBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) := NormedSpace.toIsBoundedSMul
local instance smoothHighContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) := IsBoundedSMul.continuousSMul

theorem value_contDiff (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    ContDiff ℝ 2 (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg hs) := by
  have hz : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Regularity.normalizedSource g e p he.2) := by
    simpa only [] using! Resolvent.Regularity.normalizedSource_contDiff g e he
  have hQz : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hs
      (Resolvent.Regularity.normalizedSource g e p he.2)) := by
    simpa only [] using! Resolvent.Regularity.normalizedInverse_source_contDiff g e he hg hs
  have hi : ContDiff ℝ 3 (fun p : Fock.Momentum => ⟪Resolvent.Regularity.normalizedSource g e p he.2,
      Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hs (Resolvent.Regularity.normalizedSource g e p he.2)⟫_ℂ) := by
    simpa only [] using! hz.inner ℂ hQz
  have hr := (Complex.reCLM.contDiff.comp hi).neg
  have heq : (fun p : Fock.Momentum => Resolvent.Auxiliary.selfEnergy e p he g hg hs) =
      (fun p : Fock.Momentum => -(⟪Resolvent.Regularity.normalizedSource g e p he.2,
        Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hs (Resolvent.Regularity.normalizedSource g e p he.2)⟫_ℂ).re) := by
    funext p
    exact value_bounded_formula e p he g hg hs
  rw [heq]
  simpa only [Function.comp_apply] using! hr.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

end WeakCoupling.SelfEnergy
