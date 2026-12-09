module

public import WeakCoupling.Feshbach.BlockRows

/-!
# Block One Row

The remaining exact mixed one-particle block equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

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

theorem solveOne_full_equation (q : EnergySpace P) :
    (solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q + ((eps-e-1 : ℝ) : ℂ) •
      (massOperator P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) +
      (sourceLinear g P).adjoint ((solveVacuum g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) +
      (coupling g P).adjoint ((solveHigh g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) = (energyLift P).adjoint q := by
  have hs := solveOne_equation g e eps P hg heLower he heps hsmall hd hd0 hc hzero q
  simp only [operator,correction,sourceOperator,
    reducedSource,add_apply,sub_apply,
    one_apply_eq_self,smul_apply,ContinuousLinearMap.comp_apply] at hs
  simp only [solveVacuum,solveHigh,
    smul_apply,ContinuousLinearMap.comp_apply,sub_apply,
    map_sub,map_smul]
  linear_combination (norm := module) hs

end WeakCoupling.Feshbach
