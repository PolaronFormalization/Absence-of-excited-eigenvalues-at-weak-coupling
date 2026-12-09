module

public import WeakCoupling.Threshold.Form.RadialMap
public import WeakCoupling.Threshold.Operator.DiagonalOperator

/-!
# Diagonal Form

The kinetic and self-energy contribution equals the bounded diagonal-operator pairing
after the radial transformation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem diagonalMultiplier_radial_square (q : Fock.Momentum) (hq : q ≠ 0) :
    Threshold.Operator.diagonalMultiplier e he g hg hs q*‖q‖^2 = ‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e := by
  have hn : ‖q‖^2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  rw [Threshold.Operator.diagonalMultiplier,ite_eq_right hq,add_mul,one_mul,div_mul_cancel₀ _ hn]
  ring

private theorem diagonal_scalar (q : Fock.Momentum) (hq : q ≠ 0) (z w : ℂ) :
    (starRingEnd ℂ) ((‖q‖ : ℂ)*z)*
        ((Threshold.Operator.diagonalMultiplier e he g hg hs q : ℂ)*((‖q‖ : ℂ)*w)) =
      (starRingEnd ℂ) z*((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*w := by
  calc
    _ = (starRingEnd ℂ) z*
        ((Threshold.Operator.diagonalMultiplier e he g hg hs q*‖q‖^2 : ℝ) : ℂ)*w := by
      simp only [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    _ = _ := by rw [diagonalMultiplier_radial_square e he g hg hs q hq]

variable (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)

theorem radialDiagonal_inner_integral (f h : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) volume ∧
    ⟪radialMap f,Threshold.Operator.diagonalOperator e he g hg hs C hC hquad (radialMap h)⟫_ℂ =
      ∫ q : Fock.Momentum, (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q := by
  let D := Threshold.Operator.diagonalOperator e he g hg hs C hC hquad
  have hi := L2.integrable_inner (𝕜 := ℂ) (radialMap f) (D (radialMap h))
  have hp : (fun q : Fock.Momentum => ⟪radialMap f q,D (radialMap h) q⟫_ℂ) =ᵐ[volume]
      (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        ((‖q‖^2+Resolvent.Auxiliary.selfEnergy e q he g hg hs-e : ℝ) : ℂ)*Energy.oneParticleEmbedding 0 h q) := by
    filter_upwards [radialMap_ae f,radialMap_ae h,
      Threshold.Operator.diagonalOperator_ae e he g hg hs C hC hquad (radialMap h),
      (volume : Measure Fock.Momentum).ae_ne 0] with q hf hh hd hq
    rw [hf,hd,hh,RCLike.inner_apply']
    exact diagonal_scalar e he g hg hs q hq
      (Energy.oneParticleEmbedding 0 f q) (Energy.oneParticleEmbedding 0 h q)
  refine ⟨hi.congr hp,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hp

end WeakCoupling.Threshold.Form
