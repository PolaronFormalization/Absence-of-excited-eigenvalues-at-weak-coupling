module

public import WeakCoupling.Feshbach.FullEnergyRight
public import WeakCoupling.Feshbach.OperatorSymmetry

/-!
# Full Resolvent

The full physical maximal-domain resolvent from the Schur elimination.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 < eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hd : 1/2 ≤ vacuumDenominator e eps P)
    (hd0 : 1/2 ≤ vacuumDenominator e 0 P)
    (hc : correctionConstant*|g|^2 ≤ 1/2)
    (hzero : ∀ f : Energy.OneParticleSpace P,
      0 ≤ (inner ℂ f (operator g e 0 P hg heLower he (le_refl 0) hsmall hd0 f)).re)

theorem energyInverse_right :
    (GroundState.vacuumEnergyOperator g P (e+1-eps)) * (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero) = 1 := by
  apply ContinuousLinearMap.ext
  intro q
  exact energyInverse_right_apply g e eps P hg heLower he heps hsmall hd hd0 hc hzero q

theorem energyInverse_left :
    (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero) * (GroundState.vacuumEnergyOperator g P (e+1-eps)) = 1 :=
  vacuumEnergyOperator_left_of_right g P (e+1-eps) (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero)
    (energyInverse_right g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

include hg heLower he heps hsmall hd hd0 hc hzero in
theorem nonnegative_mem_resolvent :
    e+1-eps ∈ LinearPMap.realResolventSet (hamiltonian g P) := by
  refine ⟨Analysis.Forms.physicalEnergyInverse (Hamiltonian.form g P none) (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero),?_⟩
  simpa only [Hamiltonian.form_associatedOperator] using
    Analysis.Forms.physicalEnergyInverse_isResolvent (Hamiltonian.form g P none) (e+1-eps)
    (GroundState.vacuumEnergyOperator g P (e+1-eps)) (energyInverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero)
    (GroundState.vacuumEnergyOperator_spec g P (e+1-eps))
    (energyInverse_left g e eps P hg heLower he heps hsmall hd hd0 hc hzero)
    (energyInverse_right g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

end WeakCoupling.Feshbach
