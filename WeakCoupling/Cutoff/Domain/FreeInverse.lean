module

public import WeakCoupling.Cutoff.Domain.ShiftWeights
public import WeakCoupling.Energy.Domains.WeightedConjugation
public import WeakCoupling.Energy.Domains.Multipliers

/-!
# The inverse of a shifted free operator

The shifted free weighted domain provides a bounded physical inverse with the expected
norm bound. Its sectorwise representative and graph are multiplication by the reciprocal
shifted free symbol.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Cutoff.Domain

variable (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c)

abbrev FreeShiftDomain := Analysis.WeightedDomain (freeShiftWeightedGraph P c hc)

def freeShiftCoordinates : FreeShiftDomain P c hc ≃ₗᵢ[ℂ] Fock.Space :=
  Energy.Domains.coordinates (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c)

def freeShiftInclusion : FreeShiftDomain P c hc →L[ℂ] Fock.Space :=
  Energy.Domains.inclusion (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c)

def freeShiftInverse : Fock.Space →L[ℂ] Fock.Space :=
  (freeShiftInclusion P c hc).comp (freeShiftCoordinates P c hc).symm.toLinearIsometry.toContinuousLinearMap

theorem freeShiftInverse_norm_le : ‖freeShiftInverse P c hc‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  have h := Energy.Domains.inclusion_norm_le (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c) ((freeShiftCoordinates P c hc).symm f)
  change ‖freeShiftInverse P c hc f‖ ≤ _ at h
  change ‖freeShiftInverse P c hc f‖ ≤ 1*‖f‖
  rw [one_mul]
  exact h.trans_eq ((freeShiftCoordinates P c hc).symm.norm_map f)

theorem freeShiftInverse_weighted_ae (f : Fock.Space) (n : ℕ) :
    (fun K => (freeShiftWeight P c n K : ℂ)*Energy.physicalSector n (freeShiftInverse P c hc f n) K)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (f n) := by
  let u := (freeShiftCoordinates P c hc).symm f
  have h := Energy.Domains.coordinates_physical (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c) u n
  have hi := Energy.Domains.inclusion_apply (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c) u
  change freeShiftInclusion P c hc u = _ at hi
  have hu : freeShiftCoordinates P c hc u=f := (freeShiftCoordinates P c hc).apply_symm_apply f
  change (fun K => (freeShiftWeight P c n K : ℂ)*Energy.physicalSector n (freeShiftInclusion P c hc u n) K)
    =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (f n)
  rw [hi]
  change (fun K => (freeShiftWeight P c n K : ℂ)*Energy.physicalSector n (Energy.Domains.physicalValue _ _ _ _ u n) K)
    =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (freeShiftCoordinates P c hc u n) at h
  rw [hu] at h
  exact h

theorem freeShiftInverse_graph (f : Fock.Space) :
    (freeShiftInverse P c hc f,f) ∈ (Energy.Domains.multiplier (freeShiftWeight P c)).graph :=
  (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr (fun n => freeShiftInverse_weighted_ae P c hc f n)

end WeakCoupling.Cutoff.Domain
