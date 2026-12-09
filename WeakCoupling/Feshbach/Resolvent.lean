module

public import WeakCoupling.Feshbach.FullResolvent

/-!
# Resolvent

The high-sector inverse gives a bounded one-phonon Schur operator. Positivity at
threshold implies a full-domain resolvent below threshold.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem vacuumDenominator_zero_bound (e eps : ℝ) (P : Fock.Momentum)
    (heps : 0 ≤ eps) (hd : 1/2 ≤ vacuumDenominator e eps P) :
    1/2 ≤ vacuumDenominator e 0 P := by
  unfold vacuumDenominator at *
  linarith

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)

include hc in
theorem resolvent_of_nonnegative :
    ‖highInverse g e eps P hg heLower he heps hsmall‖ ≤ 8 ∧ ‖highResolvent g e eps P hg heLower he heps hsmall‖ ≤ 4 ∧
    (∀ f : Energy.OneParticleSpace P,
      0 ≤ (⟪f,(correction g e eps P hg heLower he heps hsmall) f⟫_ℂ).re ∧
      (⟪f,(correction g e eps P hg heLower he heps hsmall) f⟫_ℂ).re ≤ correctionConstant*|g|^2*‖f‖^2 ∧
      1/2*kineticNorm P f^2-1/2*‖Energy.oneParticleEmbedding P f‖^2 ≤
        (⟪f,(operator g e eps P hg heLower he heps hsmall hd) f⟫_ℂ).re ∧
      eps*‖Energy.oneParticleEmbedding P f‖^2+(⟪f,(operator g e 0 P hg heLower he (le_refl 0) hsmall (vacuumDenominator_zero_bound e eps P heps hd)) f⟫_ℂ).re ≤
        (⟪f,(operator g e eps P hg heLower he heps hsmall hd) f⟫_ℂ).re) ∧
    ((∀ f : Energy.OneParticleSpace P, 0 ≤ (⟪f,(operator g e 0 P hg heLower he (le_refl 0) hsmall (vacuumDenominator_zero_bound e eps P heps hd)) f⟫_ℂ).re) →
      0 < eps → e+1-eps ∈ LinearPMap.realResolventSet (hamiltonian g P)) := by
  refine ⟨highInverse_norm_le g e eps P hg heLower he heps hsmall,
    highResolvent_norm_le g e eps P hg heLower he heps hsmall,?_,?_⟩
  · intro f
    exact ⟨correction_nonnegative g e eps P hg heLower he heps hsmall f,
      correction_bound g e eps P hg heLower he heps hsmall f,
      graph_lower g e eps P hg heLower he heps hsmall hd hc f,
      monotone g e eps P hg heLower he heps hsmall hd (vacuumDenominator_zero_bound e eps P heps hd) f⟩
  · intro hzero hpos
    exact nonnegative_mem_resolvent g e eps P hg heLower he hpos hsmall hd
      (vacuumDenominator_zero_bound e eps P heps hd) hc hzero

end WeakCoupling.Feshbach
