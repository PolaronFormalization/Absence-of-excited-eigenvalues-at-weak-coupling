module

public import WeakCoupling.Resolvent.Auxiliary.ComparisonMap
public import WeakCoupling.Resolvent.Auxiliary.WeightedSupport

/-!
# Physical action of the comparison map

On the supported high-particle sectors, the comparison map preserves the physical Fock vector. Sectorwise multiplier identities establish this equality on the complete weighted domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Auxiliary

theorem toEnergy_coordinates (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : AuxiliaryEnergySpace n e p he) :
    Froehlich.Fiber.energyCoordinates (-p) (toEnergy n e p he u) =
      comparisonAction n e p he
        (weightedCoordinates n e p he (u : AuxiliaryFullEnergy n e p he)) := by
  change Froehlich.Fiber.energyCoordinates (-p) ((Froehlich.Fiber.energyCoordinates (-p)).symm _) = _
  exact (Froehlich.Fiber.energyCoordinates (-p)).apply_symm_apply _

theorem comparisonAction_ae (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (u : Fock.Space) :
    (fun K => (Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight (-p)) (weight n e p) (Real.sqrt 3) m K : ℂ) •
      Energy.physicalSector m (u m) K) =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m (comparisonAction n e p he u m) :=
  Fock.Core.boundedMultiplier_ae _
    (Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable (-p))
      (weight_measurable n e p) (Real.sqrt 3))
    (Real.sqrt 3) (Real.sqrt_nonneg 3)
    (Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight (-p))
      (fun m K => weight_ge_one n m e p he K) (Real.sqrt 3) (Real.sqrt_nonneg 3))
    (Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation (-p))
      (fun m tau K => weight_permutation n m e p tau K) (Real.sqrt 3)) u m

theorem comparisonRatio_of_ge (n m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hnm : n ≤ m) (K : Fock.Configuration m) :
    Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight (-p)) (weight n e p) (Real.sqrt 3) m K =
      Froehlich.Fiber.energyWeight (-p) m K / weight n e p m K := by
  unfold Energy.Domains.comparisonRatio
  apply min_eq_right
  exact (div_le_iff₀ (zero_lt_one.trans_le (weight_ge_one n m e p he.2 K))).mpr
    (energyWeight_le_auxiliaryWeight n m e p hn he hnm K)

theorem toEnergy_physical (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (u : AuxiliaryEnergySpace n e p he.2) :
    Energy.embedding (-p) (toEnergy n e p he.2 u) =
      fullEmbedding n e p he.2 (u : AuxiliaryFullEnergy n e p he.2) := by
  apply lp.ext
  funext m
  apply (Energy.physicalSector m).injective
  apply Lp.ext
  have ht := Energy.embedding_weighted_ae (-p) (toEnergy n e p he.2 u) m
  rw [toEnergy_coordinates] at ht
  have hu := weightedCoordinates_physical n m e p he.2 u
  have ha := comparisonAction_ae n m e p he.2
    (weightedCoordinates n e p he.2 (u : AuxiliaryFullEnergy n e p he.2))
  by_cases hnm : n ≤ m
  · filter_upwards [ht,hu,ha] with K ht hu ha
    simp only [smul_eq_mul] at ht ha
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (-p) m K))))
    rw [ht,← ha,comparisonRatio_of_ge n m e p hn he hnm,← hu,Complex.ofReal_div]
    have hW : (weight n e p m K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ne_of_gt (zero_lt_one.trans_le (weight_ge_one n m e p he.2 K)))
    field_simp [hW]
  · have hmn : m < n := Nat.lt_of_not_ge hnm
    have hz : (fun K => Energy.physicalSector m
        (fullEmbedding n e p he.2 (u : AuxiliaryFullEnergy n e p he.2) m) K) =ᵐ[Fock.sectorMeasure m]
        (fun _ => (0 : ℂ)) := by
      rw [physical_below n m e p he.2 u hmn,map_zero]
      exact Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure m)
    filter_upwards [ht,hu,ha,hz] with K ht hu ha hz
    simp only [smul_eq_mul] at ht ha
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (-p) m K))))
    rw [ht,← ha,← hu]
    simp only [hz,mul_zero]

end WeakCoupling.Resolvent.Auxiliary
