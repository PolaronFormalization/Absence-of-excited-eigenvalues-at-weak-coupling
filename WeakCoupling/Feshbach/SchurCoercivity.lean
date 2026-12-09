module

public import WeakCoupling.Feshbach.SchurBounds
public import WeakCoupling.Feshbach.SchurMonotone
public import WeakCoupling.Feshbach.SchurSelfadjoint
public import WeakCoupling.Analysis.Forms.Interpolation

/-!
# Schur Coercivity

Source interpolation produces coercivity in the full isolated energy norm.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def coercivityConstant (eps : ℝ) : ℝ :=
  min (eps/(2*(1/2+eps))*(1/2)) (eps/2)

theorem coercivityConstant_pos {eps : ℝ} (h : 0 < eps) :
    0 < coercivityConstant eps := by
  unfold coercivityConstant
  apply lt_min <;> positivity

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 < eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

theorem coercive
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (hzero : ∀ f : Energy.OneParticleSpace P,
      0 ≤ (⟪f,operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f⟫_ℂ).re)
    (f : Energy.OneParticleSpace P) :
    coercivityConstant eps * ‖f‖^2 ≤
      (⟪f,operator g e eps P hg heLower he heps.le hsmall hd f⟫_ℂ).re := by
  have hm := monotone g e eps P hg heLower he heps.le hsmall hd hd0 f
  have hz := hzero f
  have hgph := graph_lower g e eps P hg heLower he heps.le hsmall hd hc f
  have hint := Analysis.Forms.graph_coercivity_interpolation heps (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)≤1/2) (show eps*‖Energy.oneParticleEmbedding P f‖^2 ≤
      (⟪f,operator g e eps P hg heLower he heps.le hsmall hd f⟫_ℂ).re by linarith) hgph
  have hk := mul_le_mul_of_nonneg_right
    (min_le_left (eps/(2*(1/2+eps))*(1/2)) (eps/2)) (sq_nonneg (kineticNorm P f))
  have hmass := mul_le_mul_of_nonneg_right
    (min_le_right (eps/(2*(1/2+eps))*(1/2)) (eps/2)) (sq_nonneg ‖Energy.oneParticleEmbedding P f‖)
  rw [kineticNorm_identity]
  unfold coercivityConstant
  nlinarith

end WeakCoupling.Feshbach
