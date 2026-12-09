module

public import WeakCoupling.Feshbach.SchurCoercivity

/-!
# Schur Inverse

The two-sided bounded energy inverse used in block elimination.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 < eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (hzero : ∀ f : Energy.OneParticleSpace P,
      0 ≤ (⟪f,operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f⟫_ℂ).re)

def inverse : Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  Analysis.Forms.coerciveEnergyInverse (operator g e eps P hg heLower he heps.le hsmall hd) (isSelfAdjoint g e eps P hg heLower he heps.le hsmall hd)
    (coercivityConstant_pos heps) (coercive g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

theorem inverse_left :
    inverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero * (operator g e eps P hg heLower he heps.le hsmall hd) = 1 :=
  Analysis.Forms.coerciveEnergyInverse_left (operator g e eps P hg heLower he heps.le hsmall hd) (isSelfAdjoint g e eps P hg heLower he heps.le hsmall hd)
    (coercivityConstant_pos heps) (coercive g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

theorem inverse_right :
    (operator g e eps P hg heLower he heps.le hsmall hd) * inverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero = 1 :=
  Analysis.Forms.coerciveEnergyInverse_right (operator g e eps P hg heLower he heps.le hsmall hd) (isSelfAdjoint g e eps P hg heLower he heps.le hsmall hd)
    (coercivityConstant_pos heps) (coercive g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

theorem inverse_norm_le :
    ‖inverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero‖ ≤ (coercivityConstant eps)⁻¹ :=
  Analysis.Forms.coerciveEnergyInverse_norm_le (operator g e eps P hg heLower he heps.le hsmall hd) (isSelfAdjoint g e eps P hg heLower he heps.le hsmall hd)
    (coercivityConstant_pos heps) (coercive g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

end WeakCoupling.Feshbach
