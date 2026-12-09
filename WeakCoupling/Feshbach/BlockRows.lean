module

public import WeakCoupling.Feshbach.BlockSolution

/-!
# Block Rows

Exact energy block equations for the elimination solution.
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

theorem solveOne_equation (q : EnergySpace P) :
    (operator g e eps P hg heLower he heps.le hsmall hd) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) = (reducedSource g e eps P hg heLower he heps hsmall) q := by
  change (operator g e eps P hg heLower he heps.le hsmall hd) ((inverse g e eps P hg heLower he heps hsmall hd hd0 hc hzero) ((reducedSource g e eps P hg heLower he heps hsmall) q)) = _
  exact congrArg (fun T : Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P =>
    T ((reducedSource g e eps P hg heLower he heps hsmall) q)) (inverse_right g e eps P hg heLower he heps hsmall hd hd0 hc hzero)

theorem solveHigh_equation (q : EnergySpace P) :
    (highOperator g P (e+1-eps)) ((solveHigh g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) + (coupling g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) =
      (Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint q := by
  change (highOperator g P (e+1-eps)) ((highInverse g e eps P hg heLower he heps.le hsmall)
    ((Hamiltonian.HighEnergySpace P 2).subtypeL.adjoint q - (coupling g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q))) +
      (coupling g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) = _
  rw [highInverse_right_apply]
  exact sub_add_cancel _ _

theorem solveVacuum_equation (q : EnergySpace P) :
    -((vacuumDenominator e eps P : ℝ) : ℂ) * ((solveVacuum g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) +
      (sourceLinear g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) = (vacuumEnergyInclusion P).adjoint q := by
  have hpos : 0 < vacuumDenominator e eps P := by linarith
  have hne : ((vacuumDenominator e eps P : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
  change -((vacuumDenominator e eps P : ℝ) : ℂ) *
    ((((vacuumDenominator e eps P)⁻¹ : ℝ) : ℂ) *
      ((sourceLinear g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) - (vacuumEnergyInclusion P).adjoint q)) +
        (sourceLinear g P) ((solveOne g e eps P hg heLower he heps hsmall hd hd0 hc hzero) q) = _
  rw [Complex.ofReal_inv]
  field_simp [hne]; ring

end WeakCoupling.Feshbach
