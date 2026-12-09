module

public import WeakCoupling.Feshbach.SchurForm

/-!
# Schur Bounds

The graph lower bound on the one-particle energy domain.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

theorem graph_lower
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (f : Energy.OneParticleSpace P) :
    1/2 * kineticNorm P f ^ 2 -
      1/2 * ‖Energy.oneParticleEmbedding P f‖^2 ≤
      (⟪f,operator g e eps P hg heLower he heps hsmall hd f⟫_ℂ).re := by
  rw [diagonal]
  have hD := correction_bound g e eps P hg heLower he heps hsmall f
  have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖f‖)
  rw [kineticNorm_identity] at hD hb
  have hm : 0 ≤ (eps-e)*‖Energy.oneParticleEmbedding P f‖^2 :=
    mul_nonneg (sub_nonneg.mpr (he.trans heps)) (sq_nonneg _)
  have hs : 0 ≤ ‖sourceLinear g P f‖^2/vacuumDenominator e eps P :=
    div_nonneg (sq_nonneg _) (by linarith)
  linarith

end WeakCoupling.Feshbach
