module

public import WeakCoupling.Cutoff.Domain.FreeInverse
public import WeakCoupling.Energy.Domains.WeightComparison

/-!
# The shifted free inverse in energy coordinates

A comparison of the shifted free weight and the energy weight lifts the free inverse
into the fiber energy space. The resulting map is bounded and agrees with the same
physical inverse.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

variable (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c)

include hc in
theorem freeShift_energy_ratio (n : ℕ) (K : Fock.Configuration n) :
    Froehlich.Fiber.energyWeight P n K/freeShiftWeight P c n K ≤ (Real.sqrt c)⁻¹ := by
  have hF := Froehlich.Fiber.freeSymbol_nonneg P n K
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  have hW : 0 < freeShiftWeight P c n K := zero_lt_one.trans_le (freeShiftWeight_lower P c hc n K)
  have hs : (Froehlich.Fiber.energyWeight P n K/freeShiftWeight P c n K)^2 ≤ 1/c := by
    rw [div_pow]
    unfold Froehlich.Fiber.energyWeight
    rw [Real.sq_sqrt (by positivity)]
    simpa only [freeShiftWeight,zero_add,add_zero,add_comm] using
      freeShift_number_ratio_sq 0 (Froehlich.Fiber.freeSymbol P n K) c (by norm_num) hF hc
  apply (sq_le_sq₀ (div_nonneg (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight P n K)) hW.le)
    (inv_nonneg.mpr (Real.sqrt_nonneg c))).mp
  refine hs.trans_eq ?_
  rw [inv_pow,Real.sq_sqrt hcpos.le]
  exact one_div c

def freeShiftEnergyAction : Fock.Space →L[ℂ] Fock.Space :=
  Fock.Core.boundedMultiplier (Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight P) (freeShiftWeight P c) (Real.sqrt c)⁻¹)
    (Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable P) (freeShiftWeight_measurable P c) _)
    (Real.sqrt c)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg c))
    (Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight P) (freeShiftWeight_lower P c hc) _ (inv_nonneg.mpr (Real.sqrt_nonneg c)))
    (Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation P) (freeShiftWeight_permutation P c) _)

def freeShiftEnergyInverse : Fock.Space →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp (freeShiftEnergyAction P c hc)

theorem freeShiftEnergyInverse_norm_le (f : Fock.Space) :
    ‖freeShiftEnergyInverse P c hc f‖ ≤ (Real.sqrt c)⁻¹*‖f‖ := by
  change ‖(Froehlich.Fiber.energyCoordinates P).symm (freeShiftEnergyAction P c hc f)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  let r := Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight P) (freeShiftWeight P c) (Real.sqrt c)⁻¹
  let hr := Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable P) (freeShiftWeight_measurable P c) (Real.sqrt c)⁻¹
  let hb := Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight P) (freeShiftWeight_lower P c hc) (Real.sqrt c)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg c))
  let hp := Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation P) (freeShiftWeight_permutation P c) (Real.sqrt c)⁻¹
  exact lp.diagonalMap_norm_le (Fock.Core.boundedSectorMultiplier r hr (Real.sqrt c)⁻¹ hb hp)
    (inv_nonneg.mpr (Real.sqrt_nonneg c)) (Fock.Core.boundedSectorMultiplier_norm r hr (Real.sqrt c)⁻¹
      (inv_nonneg.mpr (Real.sqrt_nonneg c)) hb hp) f

end WeakCoupling.Cutoff.Domain
