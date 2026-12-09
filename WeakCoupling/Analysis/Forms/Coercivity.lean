module

public import WeakCoupling.Analysis.Operators.Inverse
public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic

/-!
# Coercivity

Bounded inversion of coercive Hermitian forms on a complete energy space.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace

namespace WeakCoupling.Analysis.Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def coerciveEnergyInverse (T : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) :
    V →L[ℂ] V := ContinuousLinearMap.coerciveInverse T hT hα hp

theorem coerciveEnergyInverse_left (T : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) :
    coerciveEnergyInverse T hT hα hp * T = 1 := by
  ext u
  exact ContinuousLinearMap.coerciveInverse_left T hT hα hp u

theorem coerciveEnergyInverse_right (T : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) :
    T * coerciveEnergyInverse T hT hα hp = 1 := by
  ext u
  exact ContinuousLinearMap.coerciveInverse_right T hT hα hp u

theorem coerciveEnergyInverse_norm_le (T : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re) :
    ‖coerciveEnergyInverse T hT hα hp‖ ≤ α⁻¹ :=
  ContinuousLinearMap.coerciveInverse_norm_le T hT hα hp

/-- In Riesz coordinates this inverse solves the specified conjugate-dual
equation, including the orientation of its right-hand side. -/
theorem coerciveEnergyInverse_load (T : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re)
    (F : ConjugateLoad V) (w : V) :
    ⟪w, T (coerciveEnergyInverse T hT hα hp (loadRiesz F))⟫_ℂ = F w := by
  change ⟪w, T (ContinuousLinearMap.coerciveInverse T hT hα hp (loadRiesz F))⟫_ℂ = F w
  rw [ContinuousLinearMap.coerciveInverse_right]
  exact (loadRiesz_spec F w).symm

/-- A different chosen inverse is identified by its inverse equation. -/
theorem coerciveEnergyInverse_unique (T S : V →L[ℂ] V) (hT : T.adjoint = T)
    {α : ℝ} (hα : 0 < α) (hp : ∀ u, α * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re)
    (hST : S * T = 1) : S = coerciveEnergyInverse T hT hα hp := by
  calc
    S = S * (T * coerciveEnergyInverse T hT hα hp) := by
      rw [coerciveEnergyInverse_right, mul_one]
    _ = (S * T) * coerciveEnergyInverse T hT hα hp := (mul_assoc _ _ _).symm
    _ = coerciveEnergyInverse T hT hα hp := by rw [hST, one_mul]

/-- The interface is instantiated on a complete complex Hilbert space. -/
example (z : ℂ) :
    coerciveEnergyInverse (ContinuousLinearMap.id ℂ ℂ) ContinuousLinearMap.adjoint_id
      (by norm_num : (0 : ℝ) < 1)
      (fun u => by simpa only [ContinuousLinearMap.id_apply, one_mul,
        RCLike.re_eq_complex_re]
        using (norm_sq_eq_re_inner (𝕜 := ℂ) u).le) z = z := by
  exact ContinuousLinearMap.coerciveInverse_right (ContinuousLinearMap.id ℂ ℂ)
    ContinuousLinearMap.adjoint_id (by norm_num : (0 : ℝ) < 1)
    (fun u => by simpa only [ContinuousLinearMap.id_apply, one_mul,
      RCLike.re_eq_complex_re]
      using (norm_sq_eq_re_inner (𝕜 := ℂ) u).le) z

end WeakCoupling.Analysis.Forms
