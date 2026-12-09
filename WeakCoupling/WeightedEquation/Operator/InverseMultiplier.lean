module

public import WeakCoupling.WeightedEquation.Operator.Multiplier
public import WeakCoupling.Threshold.Operator.GroundSmallness

/-!
# Inverse Multiplier

The reciprocal diagonal coefficient defines a bounded multiplier on real L∞, with
explicit norm and almost-everywhere action.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.WeightedEquation.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def inverseMultiplierCoefficient (q : Fock.Momentum) : ℝ :=
  (Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹

theorem inverseMultiplierCoefficient_measurable :
    Measurable (inverseMultiplierCoefficient e he g hg hs) :=
  (Threshold.Operator.diagonalMultiplier_measurable e he g hg hs).inv

variable (hLower : ∀ q : Fock.Momentum, 3/4 ≤ Threshold.Operator.diagonalMultiplier e he g hg hs q)

include hLower in
theorem inverseMultiplierCoefficient_bound (q : Fock.Momentum) :
    ‖inverseMultiplierCoefficient e he g hg hs q‖ ≤ (4/3 : ℝ) := by
  have hl := hLower q
  have hp : 0 < Threshold.Operator.diagonalMultiplier e he g hg hs q := by linarith
  rw [inverseMultiplierCoefficient,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_eq_one_div]
  apply (div_le_iff₀ hp).mpr
  nlinarith

/-- Multiplication by the inverse of the measurable diagonal multiplier,
on the same ordinary real L-infinity space. -/
def inverseLinftyMultiplier :
    Lp ℝ ⊤ (volume : Measure Fock.Momentum) →L[ℝ] Lp ℝ ⊤ (volume : Measure Fock.Momentum) :=
  linftyMultiplier (inverseMultiplierCoefficient e he g hg hs)
    (inverseMultiplierCoefficient_measurable e he g hg hs) (4/3)
    (Eventually.of_forall (inverseMultiplierCoefficient_bound e he g hg hs hLower))

theorem inverseLinftyMultiplier_ae (f : Lp ℝ ⊤ (volume : Measure Fock.Momentum)) :
    inverseLinftyMultiplier e he g hg hs hLower f =ᵐ[volume]
      (fun q => (Threshold.Operator.diagonalMultiplier e he g hg hs q)⁻¹*f q) :=
  linftyMultiplier_ae _ _ _ _ f

theorem inverseLinftyMultiplier_norm_le :
    ‖inverseLinftyMultiplier e he g hg hs hLower‖ ≤ (4/3 : ℝ) :=
  linftyMultiplier_norm_le _ _ _ (by norm_num) _

/-- The lower bound needed for the multiplier is constructed at the 
ground energy, uniformly before signed coupling. -/
theorem inverseLinftyMultiplier_ground : ∃ s : ℝ, 0 < s ∧
    ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      ∃ hLower : ∀ q : Fock.Momentum, 3/4 ≤
        Threshold.Operator.diagonalMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs q,
      ‖inverseLinftyMultiplier (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs hLower‖ ≤ (4/3 : ℝ) := by
  obtain ⟨CD,C,s,hCD,hC,hs,hGround⟩ := Threshold.Operator.ground_smallness
  refine ⟨s,hs,?_⟩
  intro g hgs
  obtain ⟨he,hg,haux,hCD0,hquad,hControl,hLower⟩ := hGround g hgs
  exact ⟨he,hg,haux,hLower,inverseLinftyMultiplier_norm_le _ he g hg haux hLower⟩

end WeakCoupling.WeightedEquation.Operator
