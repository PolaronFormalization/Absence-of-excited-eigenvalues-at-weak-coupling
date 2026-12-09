module

public import WeakCoupling.Kernel.Regularity.JDerivativeBounds
public import WeakCoupling.Kernel.Regularity.DenominatorNineBounds
public import WeakCoupling.Analysis.Calculus.LocalDerivatives

/-!
# Derivative bounds for C

The reciprocal-denominator estimates and the bounds for J control the mixed derivatives of C through order three, uniformly on the prescribed closed momentum ball.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

theorem c_iterated_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3)
      (x : Fin 9 → ℝ), ‖coordinateBlock 0 x‖ ≤ 1/4 →
      ‖iteratedFDeriv ℝ k (cCoordinates e he g hg hs) x‖ ≤ C := by
  obtain ⟨CD,hCD,hD⟩ := denominatorNine_iterated_uniform
  obtain ⟨CJ,hCJ,hJ⟩ := j_iterated_uniform
  refine ⟨CD+CJ,by positivity,?_⟩
  intro e he g hg hs k hk x hx
  let D := fun y : Fin 9 → ℝ => (((1+e-‖coordinateBlock 0 y‖^2)⁻¹ : ℝ) : ℂ)
  have hsmall : ‖coordinateBlock 0 x‖ < 1/3 := by linarith
  have hD3 : ContDiffAt ℝ 3 D x := by
    have h := (denominator_contDiffAt e he (jointCoordinates x) hsmall).comp x
      jointCoordinates.contDiff.contDiffAt
    simpa only [D,Function.comp_def,jointCoordinates_apply] using! h
  have hJ3 : ContDiff ℝ 3 (jCoordinates e he g hg hs) :=
    jCoordinates_contDiff e he g hg hs
  have hfun : cCoordinates e he g hg hs = D-jCoordinates e he g hg hs := by
    funext y
    rfl
  have hsub := iteratedFDeriv_sub_apply (x := x)
    (hD3.of_le (by exact_mod_cast hk)) (hJ3.of_le (by exact_mod_cast hk)).contDiffAt
  rw [hfun,hsub]
  exact (norm_sub_le _ _).trans (add_le_add (hD e he k hk x hx) (hJ e he g hg hs k hk x))

/-- All canonical ordinary mixed partials through order three share the same
constant. Closed-ball boundary points use the open-third derivative. -/
theorem c_multiPartial_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (alpha : Fin 9 → ℕ)
      (_ha : (∑ i,alpha i) ≤ 3) (x : Fin 9 → ℝ), ‖coordinateBlock 0 x‖ ≤ 1/4 →
      ‖Analysis.Calculus.coordinateMultiPartial alpha (cCoordinates e he g hg hs) x‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := c_iterated_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs alpha ha x hx
  have hAt : ContDiffAt ℝ (∑ i,alpha i : ℕ) (cCoordinates e he g hg hs) x :=
    (cCoordinates_contDiffAt_closedBall e he g hg hs x hx).of_le (by exact_mod_cast ha)
  exact (Analysis.Calculus.coordinateMultiPartial_norm_le_iterated_at alpha
    (cCoordinates e he g hg hs) x hAt).trans
      (hB e he g hg hs (∑ i,alpha i) ha x hx)

end WeakCoupling.Kernel.Regularity
