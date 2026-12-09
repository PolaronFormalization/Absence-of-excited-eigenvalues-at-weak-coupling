module

public import WeakCoupling.Threshold.Operator.Multiplier

/-!
# Diagonal Operator

The bounded multiplication operator. The perturbation presentation keeps its
quantitative distance from the identity explicit.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
  (C : ℝ) (hC : 0 ≤ C)
  (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)

private theorem multiplierError_measurable :
    Measurable (fun q : Fock.Momentum => ((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp
    ((diagonalMultiplier_measurable e he g hg hs).sub measurable_const)

include hC hquad in
private theorem multiplierError_bound :
    ∀ᵐ q : Fock.Momentum ∂volume,
      ‖((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ)‖ ≤ C*g^2 := by
  exact Filter.Eventually.of_forall (fun q => by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      diagonalMultiplier_sub_one_bound e he g hg hs C hC hquad q)

/-- The bounded multiplication operator. The perturbation presentation
keeps its quantitative distance from the identity explicit. -/
def diagonalOperator : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
  ContinuousLinearMap.id ℂ Fock.OneParticleSpace +
    MathPhys.L2.boundedMultiplier (C := C*g^2) (fun q : Fock.Momentum =>
      ((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ))
      (by exact multiplierError_measurable e he g hg hs)
      (by exact multiplierError_bound e he g hg hs C hC hquad)

theorem diagonalOperator_sub_id_norm :
    ‖diagonalOperator e he g hg hs C hC hquad-ContinuousLinearMap.id ℂ Fock.OneParticleSpace‖ ≤ C*g^2 := by
  unfold diagonalOperator
  rw [add_sub_cancel_left]
  exact MathPhys.L2.boundedMultiplier_opNorm_le _ _ (mul_nonneg hC (sq_nonneg g)) _

theorem diagonalOperator_ae (f : Fock.OneParticleSpace) :
    diagonalOperator e he g hg hs C hC hquad f =ᵐ[volume]
      (fun q => (diagonalMultiplier e he g hg hs q : ℂ)*f q) := by
  let E : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace := MathPhys.L2.boundedMultiplier
    (fun q : Fock.Momentum => ((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ))
    (multiplierError_measurable e he g hg hs) (multiplierError_bound e he g hg hs C hC hquad)
  have hE := MathPhys.L2.boundedMultiplier_ae
    (fun q : Fock.Momentum => ((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ))
    (multiplierError_measurable e he g hg hs) (multiplierError_bound e he g hg hs C hC hquad) f
  change f+E f =ᵐ[volume] (fun q => (diagonalMultiplier e he g hg hs q : ℂ)*f q)
  filter_upwards [Lp.coeFn_add f (E f),hE] with q hadd herror
  change ((diagonalMultiplier e he g hg hs q-1 : ℝ) : ℂ) • f q = E f q at herror
  rw [hadd]
  change f q+E f q = (diagonalMultiplier e he g hg hs q : ℂ)*f q
  rw [←herror]
  simp only [smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end WeakCoupling.Threshold.Operator
