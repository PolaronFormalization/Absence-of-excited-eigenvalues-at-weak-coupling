module

public import WeakCoupling.Fock.Core.GraphDensity

/-!
# Core density in the energy and free graph norms

The weighted density result applies to the fiber energy embedding and the free graph
embedding. The bounded-momentum core is consequently dense in both the energy norm and
the free operator graph norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace WeakCoupling.Fock.Core

theorem energyCore_dense (P : Fock.Momentum) :
    Dense {x : EnergySpace P | Energy.embedding P x ∈ domain} := by
  let j : Fock.Space →L[ℂ] Fock.Space :=
    (Energy.embedding P).comp (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap
  have hj : ∀ x n, (fun k => (Froehlich.Fiber.energyWeight P n k : ℂ) * Energy.physicalSector n (j x n) k)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (x n) := by
    intro x n
    simpa only [j, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, smul_eq_mul] using
      Energy.embedding_weighted_ae P ((Froehlich.Fiber.energyCoordinates P).symm x) n
  have hd := weightedEmbedding_core_dense j (Froehlich.Fiber.energyWeight P)
    (fun n k => zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n k)) hj
  have hp := hd.preimage (Froehlich.Fiber.energyCoordinates P).toHomeomorph.isOpenMap
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, Set.preimage_ofPred_eq, j, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hp

theorem freeOperatorCore_dense (P : Fock.Momentum) :
    Dense {x : Energy.GraphSpace P | Energy.graphEmbedding P x ∈ domain} := by
  let j : Fock.Space →L[ℂ] Fock.Space :=
    (Energy.graphEmbedding P).comp (Energy.graphCoordinates P).symm.toLinearIsometry.toContinuousLinearMap
  have hj : ∀ x n, (fun k => (Froehlich.Fiber.graphWeight P n k : ℂ) * Energy.physicalSector n (j x n) k)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (x n) := by
    intro x n
    simpa only [j, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, smul_eq_mul] using
      Energy.graphEmbedding_weighted_ae P ((Energy.graphCoordinates P).symm x) n
  have hd := weightedEmbedding_core_dense j (Froehlich.Fiber.graphWeight P)
    (fun n k => zero_lt_one.trans_le (Froehlich.Fiber.one_le_graphWeight P n k)) hj
  have hp := hd.preimage (Energy.graphCoordinates P).toHomeomorph.isOpenMap
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, Set.preimage_ofPred_eq, j, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hp

end WeakCoupling.Fock.Core
