module

public import WeakCoupling.Resolvent.Regularity.SourceEnergy

/-!
# A bounded formula for the self-energy

The singular source pairing is rewritten using bounded operators on the energy space. This representation gives a uniform bound of quadratic order in the coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.SelfEnergy

theorem normalizedInverse_isSelfAdjoint (g : ℝ) (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ≤ 0) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    (Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall).adjoint =
      Resolvent.Auxiliary.normalizedInverse g n e p he hg hsmall :=
  Analysis.Operators.inverse_isSelfAdjoint _ _ (Resolvent.Auxiliary.normalizedOperator_isSelfAdjoint g n e p he)
    (Resolvent.Auxiliary.normalizedInverse_left g n e p he hg hsmall)
    (Resolvent.Auxiliary.normalizedInverse_right g n e p he hg hsmall)

theorem source_inverse_inner_real (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    (⟪Resolvent.Regularity.normalizedSource g e p he,
      Resolvent.Auxiliary.normalizedInverse g 1 e p he hg hsmall (Resolvent.Regularity.normalizedSource g e p he)⟫_ℂ).im = 0 := by
  let z := Resolvent.Regularity.normalizedSource g e p he
  let Q := Resolvent.Auxiliary.normalizedInverse g 1 e p he hg hsmall
  have hQ : Q.adjoint = Q := normalizedInverse_isSelfAdjoint g 1 e p he hg hsmall
  have hs : ⟪Q z,z⟫_ℂ = ⟪z,Q z⟫_ℂ := by
    simpa only [hQ] using Q.adjoint_inner_left z z
  have hi := congrArg Complex.im hs
  have hc := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) z (Q z))
  simp only [Complex.conj_im] at hc
  change (⟪z,Q z⟫_ℂ).im = 0
  linarith

variable (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem groundSourceEnergy_bounded_pairing :
    Symmetry.highFiberSourceLoad g (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall) =
      ⟪Resolvent.Regularity.normalizedSource g e p he.2,
        Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (Resolvent.Regularity.normalizedSource g e p he.2)⟫_ℂ := by
  let z := Resolvent.Regularity.normalizedSource g e p he.2
  let Q := Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall
  rw [Resolvent.Regularity.groundSourceEnergy_formula]
  change Energy.sourceLoad g (-p)
    (Resolvent.Auxiliary.energyLiftEquivalence 1 e p (by norm_num) he (Q z) : EnergySpace (-p)) = _
  rw [Resolvent.Auxiliary.energyLiftEquivalence_val]
  have hp := (Resolvent.Regularity.normalizedSource_pairing g e p he.2 (Q z)).symm
  have hQ : Q.adjoint = Q := normalizedInverse_isSelfAdjoint g 1 e p he.2 hg hsmall
  have hs : ⟪Q z,z⟫_ℂ = ⟪z,Q z⟫_ℂ := by
    simpa only [hQ] using Q.adjoint_inner_left z z
  exact hp.trans hs

theorem value_bounded_formula :
    Resolvent.Auxiliary.selfEnergy e p he g hg hsmall =
      -(⟪Resolvent.Regularity.normalizedSource g e p he.2,
        Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (Resolvent.Regularity.normalizedSource g e p he.2)⟫_ℂ).re := by
  unfold Resolvent.Auxiliary.selfEnergy
  rw [groundSourceEnergy_bounded_pairing e p he g hg hsmall]

theorem value_bounded_complex :
    (Resolvent.Auxiliary.selfEnergy e p he g hg hsmall : ℂ) =
      -⟪Resolvent.Regularity.normalizedSource g e p he.2,
        Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (Resolvent.Regularity.normalizedSource g e p he.2)⟫_ℂ := by
  apply Complex.ext
  · simp only [Complex.ofReal_re,Complex.neg_re,value_bounded_formula]
  · simp only [Complex.ofReal_im,Complex.neg_im,
      source_inverse_inner_real g e p he.2 hg hsmall,neg_zero]

theorem value_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2),
      |Resolvent.Auxiliary.selfEnergy e p he g hg hsmall| ≤ C*g^2 := by
  obtain ⟨Cz,hCz,hz⟩ := Resolvent.Regularity.normalizedSources_uniform_bound
  refine ⟨2*Cz,by positivity,?_⟩
  intro g e p he hg hsmall
  let z := Resolvent.Regularity.normalizedSource g e p he.2
  let Q := Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall
  have hQz : ‖Q z‖ ≤ 2*‖z‖ := (Q.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (Resolvent.Auxiliary.normalizedInverse_norm_le g 1 e p he.2 hg hsmall) (norm_nonneg z))
  rw [value_bounded_formula e p he g hg hsmall,abs_neg]
  calc
    _ ≤ ‖⟪z,Q z⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖z‖*‖Q z‖ := norm_inner_le_norm z (Q z)
    _ ≤ ‖z‖*(2*‖z‖) := mul_le_mul_of_nonneg_left hQz (norm_nonneg z)
    _ = 2*‖z‖^2 := by ring
    _ ≤ 2*(Cz*g^2) := mul_le_mul_of_nonneg_left (hz g e p he.2) (by norm_num)
    _ = _ := by ring

end WeakCoupling.SelfEnergy
