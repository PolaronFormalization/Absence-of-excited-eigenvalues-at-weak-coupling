module

public import WeakCoupling.Resolvent.Auxiliary.ComparisonPhysical
public import WeakCoupling.Resolvent.Auxiliary.ReverseWeights

/-!
# The reverse energy comparison

The reciprocal weight ratio defines a bounded map from the fiber energy space into the auxiliary weighted space. Its sector formula shows that the physical vector is preserved.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Auxiliary

def reverseAction (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Fock.Space →L[ℂ] Fock.Space :=
  Fock.Core.boundedMultiplier (Energy.Domains.comparisonRatio (weight n e p) (Froehlich.Fiber.energyWeight (-p)) (Real.sqrt (5/4 : ℝ)))
    (Energy.Domains.comparisonRatio_measurable _ _ (weight_measurable n e p)
      (Froehlich.Fiber.energyWeight_measurable (-p)) (Real.sqrt (5/4 : ℝ)))
    (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg _)
    (Energy.Domains.comparisonRatio_bound _ _ (fun m K => weight_ge_one n m e p he K)
      (Froehlich.Fiber.one_le_energyWeight (-p)) (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg _))
    (Energy.Domains.comparisonRatio_permutation _ _ (fun m tau K => weight_permutation n m e p tau K)
      (Froehlich.Fiber.energyWeight_permutation (-p)) (Real.sqrt (5/4 : ℝ)))

def fromEnergyFull (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    EnergySpace (-p) →L[ℂ] AuxiliaryFullEnergy n e p he :=
  (weightedCoordinates n e p he).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((reverseAction n e p he).comp (Froehlich.Fiber.energyCoordinates (-p)).toLinearIsometry.toContinuousLinearMap)

theorem fromEnergyFull_norm_le (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : EnergySpace (-p)) :
    ‖fromEnergyFull n e p he u‖ ≤ Real.sqrt (5/4 : ℝ) * ‖u‖ := by
  let r := Energy.Domains.comparisonRatio (weight n e p) (Froehlich.Fiber.energyWeight (-p)) (Real.sqrt (5/4 : ℝ))
  let hr := Energy.Domains.comparisonRatio_measurable _ _ (weight_measurable n e p)
    (Froehlich.Fiber.energyWeight_measurable (-p)) (Real.sqrt (5/4 : ℝ))
  let hb := Energy.Domains.comparisonRatio_bound _ _ (fun m K => weight_ge_one n m e p he K)
    (Froehlich.Fiber.one_le_energyWeight (-p)) (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg (5/4 : ℝ))
  let hp := Energy.Domains.comparisonRatio_permutation _ _ (fun m tau K => weight_permutation n m e p tau K)
    (Froehlich.Fiber.energyWeight_permutation (-p)) (Real.sqrt (5/4 : ℝ))
  have h := lp.diagonalMap_norm_le (Fock.Core.boundedSectorMultiplier r hr (Real.sqrt (5/4 : ℝ)) hb hp)
    (Real.sqrt_nonneg (5/4 : ℝ))
    (Fock.Core.boundedSectorMultiplier_norm r hr (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg _) hb hp)
    (Froehlich.Fiber.energyCoordinates (-p) u)
  change ‖(weightedCoordinates n e p he).symm
    (reverseAction n e p he (Froehlich.Fiber.energyCoordinates (-p) u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact h.trans_eq (congrArg (fun a : ℝ => Real.sqrt (5/4 : ℝ)*a) ((Froehlich.Fiber.energyCoordinates (-p)).norm_map u))

theorem fullWeightedCoordinates_physical (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryFullEnergy n e p he) :
    (fun K => (weight n e p m K : ℂ) * Energy.physicalSector m
      (fullEmbedding n e p he u m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m (weightedCoordinates n e p he u m) := by
  have h := Energy.Domains.coordinates_physical (weight n e p)
    (weight_measurable n e p) (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K) u m
  have hi := Energy.Domains.inclusion_apply (weight n e p)
    (weight_measurable n e p) (fun m K => weight_ge_one n m e p he K)
    (fun m tau K => weight_permutation n m e p tau K) u
  change fullEmbedding n e p he u = _ at hi
  rw [hi]
  exact h

theorem reverseAction_ae (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : Fock.Space) :
    (fun K => (Energy.Domains.comparisonRatio (weight n e p) (Froehlich.Fiber.energyWeight (-p)) (Real.sqrt (5/4 : ℝ)) m K : ℂ) •
      Energy.physicalSector m (u m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m (reverseAction n e p he u m) :=
  Fock.Core.boundedMultiplier_ae _
    (Energy.Domains.comparisonRatio_measurable _ _ (weight_measurable n e p)
      (Froehlich.Fiber.energyWeight_measurable (-p)) (Real.sqrt (5/4 : ℝ)))
    (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg _)
    (Energy.Domains.comparisonRatio_bound _ _ (fun m K => weight_ge_one n m e p he K)
      (Froehlich.Fiber.one_le_energyWeight (-p)) (Real.sqrt (5/4 : ℝ)) (Real.sqrt_nonneg _))
    (Energy.Domains.comparisonRatio_permutation _ _ (fun m tau K => weight_permutation n m e p tau K)
      (Froehlich.Fiber.energyWeight_permutation (-p)) (Real.sqrt (5/4 : ℝ))) u m

theorem fromEnergyFull_physical (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (u : EnergySpace (-p)) :
    fullEmbedding n e p he.2 (fromEnergyFull n e p he.2 u) = Energy.embedding (-p) u := by
  apply lp.ext
  funext m
  apply (Energy.physicalSector m).injective
  apply Lp.ext
  have ht := fullWeightedCoordinates_physical n m e p he.2
    (fromEnergyFull n e p he.2 u)
  have hc : weightedCoordinates n e p he.2 (fromEnergyFull n e p he.2 u) =
      reverseAction n e p he.2 (Froehlich.Fiber.energyCoordinates (-p) u) := by
    change weightedCoordinates n e p he.2
      ((weightedCoordinates n e p he.2).symm _) = _
    exact (weightedCoordinates n e p he.2).apply_symm_apply _
  rw [hc] at ht
  have hu := Energy.embedding_weighted_ae (-p) u m
  have ha := reverseAction_ae n m e p he.2 (Froehlich.Fiber.energyCoordinates (-p) u)
  filter_upwards [ht,hu,ha] with K ht hu ha
  simp only [smul_eq_mul] at hu ha
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (weight_ge_one n m e p he.2 K))))
  have hr : Energy.Domains.comparisonRatio (weight n e p) (Froehlich.Fiber.energyWeight (-p)) (Real.sqrt (5/4 : ℝ)) m K =
      weight n e p m K / Froehlich.Fiber.energyWeight (-p) m K :=
    min_eq_right ((div_le_iff₀ (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (-p) m K))).mpr
      (weight_le_energyWeight n m e p he K))
  rw [ht,← ha,hr,← hu,Complex.ofReal_div]
  have hW : (Froehlich.Fiber.energyWeight (-p) m K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (-p) m K)))
  field_simp [hW]

end WeakCoupling.Resolvent.Auxiliary
