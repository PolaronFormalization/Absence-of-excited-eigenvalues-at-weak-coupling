module

public import WeakCoupling.Threshold.Operator.DiagonalOperator
public import WeakCoupling.Symmetry.Annihilation

/-!
# Diagonal Symmetry

The real diagonal multiplier defines a self-adjoint operator that commutes with complex
conjugation.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Operator

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)
  (C : ℝ) (hC : 0 ≤ C)
  (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ C*g^2*‖q‖^2)

/-- A real bounded multiplier is self-adjoint. -/
theorem diagonalOperator_isSelfAdjoint :
    (diagonalOperator e he g hg hs C hC hquad).adjoint =
      diagonalOperator e he g hg hs C hC hquad := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f h
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [diagonalOperator_ae e he g hg hs C hC hquad f,
    diagonalOperator_ae e he g hg hs C hC hquad h] with q hf hh
  rw [hf,hh]
  change ⟪(diagonalMultiplier e he g hg hs q : ℂ) • f q,h q⟫_ℂ =
    ⟪f q,(diagonalMultiplier e he g hg hs q : ℂ) • h q⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem diagonalOperator_conjugation (f : Fock.OneParticleSpace) :
    diagonalOperator e he g hg hs C hC hquad (_root_.Fock.oneParticleConjugation f) =
      _root_.Fock.oneParticleConjugation (diagonalOperator e he g hg hs C hC hquad f) := by
  apply Lp.ext
  filter_upwards [diagonalOperator_ae e he g hg hs C hC hquad (_root_.Fock.oneParticleConjugation f),
    diagonalOperator_ae e he g hg hs C hC hquad f,
    _root_.Fock.oneParticleConjugation_ae f,
    _root_.Fock.oneParticleConjugation_ae (diagonalOperator e he g hg hs C hC hquad f)] with q hc hf hconj hresult
  rw [hc,hresult,hf,hconj,map_mul,Complex.conj_ofReal]

end WeakCoupling.Threshold.Operator
