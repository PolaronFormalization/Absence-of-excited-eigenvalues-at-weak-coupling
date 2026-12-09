module

public import WeakCoupling.Feshbach.Coupling

/-!
# Correction

The one-phonon Schur construction nonnegative high-sector Schur correction, with the
constant sixteen times the square of the mixed-field constant.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def correctionConstant : ℝ := 16*Interaction.mixedConstant^2

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

def correction : Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  (coupling g P).adjoint.comp
    ((highInverse g e eps P hg heLower he heps hsmall).comp (coupling g P))

theorem correction_spec (f h : Energy.OneParticleSpace P) :
    ⟪f,correction g e eps P hg heLower he heps hsmall h⟫_ℂ =
      ⟪coupling g P f,
        highInverse g e eps P hg heLower he heps hsmall (coupling g P h)⟫_ℂ := by
  rw [correction,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    (coupling g P).adjoint_inner_right]

theorem correction_nonnegative (f : Energy.OneParticleSpace P) :
    0 ≤ (⟪f,correction g e eps P hg heLower he heps hsmall f⟫_ℂ).re := by
  rw [correction_spec]
  exact highInverse_nonnegative g e P hg heLower he hsmall eps heps _

theorem correction_bound (f : Energy.OneParticleSpace P) :
    (⟪f,correction g e eps P hg heLower he heps hsmall f⟫_ℂ).re ≤
      correctionConstant*|g|^2*‖f‖^2 := by
  rw [correction_spec]
  let R := highInverse g e eps P hg heLower he heps hsmall
  let z := coupling g P f
  have hR : ‖R‖ ≤ 8 := highInverse_norm_le g e eps P hg heLower he heps hsmall
  have hRz : ‖R z‖ ≤ 8*‖z‖ := (R.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hR (norm_nonneg z))
  have hW := coupling_norm_le g P (hg.trans (by norm_num))
  have hz : ‖z‖ ≤ (Real.sqrt 2*Interaction.mixedConstant*|g|)*‖f‖ :=
    ((coupling g P).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right hW (norm_nonneg f))
  have hc := Interaction.mixedConstant_pos
  have hsq : ‖z‖^2 ≤ ((Real.sqrt 2*Interaction.mixedConstant*|g|)*‖f‖)^2 :=
    (sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr hz
  have hinner := (Complex.re_le_norm (⟪z,R z⟫_ℂ)).trans (norm_inner_le_norm (𝕜 := ℂ) z (R z))
  change (⟪z,R z⟫_ℂ).re ≤ _
  calc
    _ ≤ 8*‖z‖^2 := hinner.trans (by
      calc
        ‖z‖*‖R z‖ ≤ ‖z‖*(8*‖z‖) := mul_le_mul_of_nonneg_left hRz (norm_nonneg z)
        _ = _ := by ring)
    _ ≤ 8*((Real.sqrt 2*Interaction.mixedConstant*|g|)*‖f‖)^2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp only [correctionConstant]
      ring

end WeakCoupling.Feshbach
