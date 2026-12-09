module

public import WeakCoupling.Feshbach.SchurForm

/-!
# Schur Monotone

Monotonicity on all original one-particle energy vectors.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

theorem monotone
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (f : Energy.OneParticleSpace P) :
    eps * ‖Energy.oneParticleEmbedding P f‖^2 +
      (⟪f,operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f⟫_ℂ).re ≤
      (⟪f,operator g e eps P hg heLower he heps hsmall hd f⟫_ℂ).re := by
  rw [diagonal,diagonal]
  have hD := highInverse_decreasing g e P hg heLower he hsmall 0 eps
    (by norm_num) heps (coupling g P f)
  rw [← correction_spec,← correction_spec] at hD
  have hp : 0 < vacuumDenominator e eps P := by linarith
  have horder : vacuumDenominator e eps P ≤ vacuumDenominator e 0 P := by
    unfold vacuumDenominator
    linarith
  have hi := one_div_le_one_div_of_le hp horder
  have hs := mul_le_mul_of_nonneg_left hi (sq_nonneg ‖sourceLinear g P f‖)
  simp only [div_eq_mul_inv,one_mul] at hs ⊢
  linarith

end WeakCoupling.Feshbach
