module

public import WeakCoupling.Cutoff.Domain.EnergyInverse
public import WeakCoupling.Energy.Number

/-!
# The shifted free inverse in number coordinates

The energy-space inverse has the expected physical representative and can be lifted
further to the number form space. A square-root shift estimate bounds the resulting map,
which controls the cutoff field in the Neumann argument.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Cutoff.Domain

variable (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c)

theorem freeShiftEnergyInverse_coordinates (f : Fock.Space) :
    Froehlich.Fiber.energyCoordinates P (freeShiftEnergyInverse P c hc f)=freeShiftEnergyAction P c hc f := by
  change Froehlich.Fiber.energyCoordinates P ((Froehlich.Fiber.energyCoordinates P).symm _) = _
  exact (Froehlich.Fiber.energyCoordinates P).apply_symm_apply _

theorem freeShiftEnergyAction_ae (f : Fock.Space) (n : ℕ) :
    (fun K => (Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight P) (freeShiftWeight P c) (Real.sqrt c)⁻¹ n K : ℂ) •
      Energy.physicalSector n (f n) K) =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (freeShiftEnergyAction P c hc f n) :=
  Fock.Core.boundedMultiplier_ae _
    (Energy.Domains.comparisonRatio_measurable _ _ (Froehlich.Fiber.energyWeight_measurable P) (freeShiftWeight_measurable P c) _)
    (Real.sqrt c)⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg c))
    (Energy.Domains.comparisonRatio_bound _ _ (Froehlich.Fiber.one_le_energyWeight P) (freeShiftWeight_lower P c hc) _ (inv_nonneg.mpr (Real.sqrt_nonneg c)))
    (Energy.Domains.comparisonRatio_permutation _ _ (Froehlich.Fiber.energyWeight_permutation P) (freeShiftWeight_permutation P c) _) f n

include hc in
theorem freeShiftComparisonRatio_eq (n : ℕ) (K : Fock.Configuration n) :
    Energy.Domains.comparisonRatio (Froehlich.Fiber.energyWeight P) (freeShiftWeight P c) (Real.sqrt c)⁻¹ n K =
      Froehlich.Fiber.energyWeight P n K/freeShiftWeight P c n K := by
  unfold Energy.Domains.comparisonRatio
  exact min_eq_right (freeShift_energy_ratio P c hc n K)

theorem freeShiftEnergyInverse_physical (f : Fock.Space) :
    Energy.embedding P (freeShiftEnergyInverse P c hc f)=freeShiftInverse P c hc f := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have ht := Energy.embedding_weighted_ae P (freeShiftEnergyInverse P c hc f) n
  rw [freeShiftEnergyInverse_coordinates] at ht
  have ha := freeShiftEnergyAction_ae P c hc f n
  have hw := freeShiftInverse_weighted_ae P c hc f n
  filter_upwards [ht,ha,hw] with K ht ha hw
  simp only [smul_eq_mul] at ht ha
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n K))))
  rw [ht,←ha,freeShiftComparisonRatio_eq P c hc n K,←hw,Complex.ofReal_div]
  have hW : (freeShiftWeight P c n K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (freeShiftWeight_lower P c hc n K)))
  field_simp [hW]

def freeShiftNumberInverse : Fock.Space →L[ℂ] Fock.NumberFormSpace :=
  (Energy.numberCoordinates P).comp (freeShiftEnergyInverse P c hc)

theorem freeShiftNumberInverse_physical (f : Fock.Space) :
    Fock.numberFormEmbedding (freeShiftNumberInverse P c hc f)=freeShiftInverse P c hc f := by
  change Fock.numberFormEmbedding (Energy.numberCoordinates P (freeShiftEnergyInverse P c hc f))=_
  rw [Energy.numberCoordinates_intertwines,freeShiftEnergyInverse_physical]

theorem freeShiftNumberInverse_norm_le (f : Fock.Space) :
    ‖freeShiftNumberInverse P c hc f‖ ≤ (Real.sqrt c)⁻¹*‖f‖ :=
  (Energy.numberCoordinates_norm_le P (freeShiftEnergyInverse P c hc f)).trans
    (freeShiftEnergyInverse_norm_le P c hc f)

end WeakCoupling.Cutoff.Domain
