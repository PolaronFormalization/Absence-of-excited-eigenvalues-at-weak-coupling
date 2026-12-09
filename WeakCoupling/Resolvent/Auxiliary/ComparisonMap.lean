module

public import WeakCoupling.Resolvent.Auxiliary.WeightedSpace
public import WeakCoupling.Energy.Domains.WeightComparison

/-!
# Comparison with the fiber energy space

The ratio of the fiber and auxiliary weights defines a bounded map from the auxiliary energy space into the fiber energy space. Its norm is uniform on the allowed reference-energy interval.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Resolvent.Auxiliary

def comparisonAction (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Fock.Space →L[ℂ] Fock.Space :=
  Fock.Core.boundedMultiplier (Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight (-p)) (weight n e p) (Real.sqrt 3))
    (Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable (-p))
      (weight_measurable n e p) (Real.sqrt 3))
    (Real.sqrt 3) (Real.sqrt_nonneg 3)
    (Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight (-p))
      (fun m K => weight_ge_one n m e p he K) (Real.sqrt 3) (Real.sqrt_nonneg 3))
    (Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation (-p))
      (fun m tau K => weight_permutation n m e p tau K) (Real.sqrt 3))

def toEnergy (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    AuxiliaryEnergySpace n e p he →L[ℂ] EnergySpace (-p) :=
  (Froehlich.Fiber.energyCoordinates (-p)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((comparisonAction n e p he).comp
      ((weightedCoordinates n e p he).toLinearIsometry.toContinuousLinearMap.comp
        (AuxiliaryEnergySpace n e p he).subtypeL))

theorem comparisonAction_norm_le (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : Fock.Space) : ‖comparisonAction n e p he u‖ ≤ Real.sqrt 3 * ‖u‖ := by
  let r := Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight (-p)) (weight n e p) (Real.sqrt 3)
  let hr := Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable (-p))
    (weight_measurable n e p) (Real.sqrt 3)
  let hb := Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight (-p))
    (fun m K => weight_ge_one n m e p he K) (Real.sqrt 3) (Real.sqrt_nonneg 3)
  let hp := Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation (-p))
    (fun m tau K => weight_permutation n m e p tau K) (Real.sqrt 3)
  exact lp.diagonalMap_norm_le (Fock.Core.boundedSectorMultiplier r hr (Real.sqrt 3) hb hp)
    (Real.sqrt_nonneg 3) (Fock.Core.boundedSectorMultiplier_norm r hr (Real.sqrt 3) (Real.sqrt_nonneg 3) hb hp) u

theorem toEnergy_norm_le (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) :
    ‖toEnergy n e p he u‖ ≤ Real.sqrt 3 * ‖u‖ := by
  change ‖(Froehlich.Fiber.energyCoordinates (-p)).symm (comparisonAction n e p he
    (weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he)))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (comparisonAction_norm_le n e p he _).trans_eq
    (congrArg (fun a : ℝ => Real.sqrt 3 * a) ((weightedCoordinates n e p he).norm_map u))

end WeakCoupling.Resolvent.Auxiliary
