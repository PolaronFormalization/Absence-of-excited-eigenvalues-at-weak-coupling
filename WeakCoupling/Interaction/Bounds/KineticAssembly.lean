module

public import WeakCoupling.Interaction.Bounds.KineticDomain

/-!
# Kinetic Assembly

Bounded energy-to-physical shifted momentum actions, identified with their maximal
multiplication graphs.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.Bounds

def energyKineticComponent (P : Fock.Momentum) (a : Fin 3) : EnergySpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (energyKineticSector P a) zero_le_one (energyKineticSector_norm P a)).comp
    (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem energyKineticComponent_apply (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) (n : ℕ) :
    energyKineticComponent P a x n = energyKineticSector P a n (Froehlich.Fiber.energyCoordinates P x n) := rfl

theorem energyKineticComponent_norm_le (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) :
    ‖energyKineticComponent P a x‖ ≤ ‖x‖ := by
  have h := lp.diagonalMap_norm_le (energyKineticSector P a) zero_le_one
    (energyKineticSector_norm P a) (Froehlich.Fiber.energyCoordinates P x)
  rw [one_mul,(Froehlich.Fiber.energyCoordinates P).norm_map] at h
  exact h

theorem energyKineticComponent_ae (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) (n : ℕ) :
    (fun K => (energyKineticSymbol P a n K : ℂ) • Energy.physicalSector n (Energy.embedding P x n) K)
      =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (energyKineticComponent P a x n) := by
  filter_upwards [Energy.embedding_weighted_ae P x n,
    energyKineticSector_ae P a n (Froehlich.Fiber.energyCoordinates P x n)] with K hw hm
  rw [energyKineticComponent_apply,← hm,← hw,smul_smul]
  have hn : Froehlich.Fiber.energyWeight P n K ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n K))
  have hr : (energyKineticRatio P a n K : ℂ) * (Froehlich.Fiber.energyWeight P n K : ℂ) =
      (energyKineticSymbol P a n K : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg (fun t : ℝ => (t : ℂ)) (div_mul_cancel₀ (energyKineticSymbol P a n K) hn)
  rw [hr]

theorem energyKineticComponent_graph (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) :
    (Energy.embedding P x,energyKineticComponent P a x) ∈
      (Energy.Domains.multiplier (energyKineticSymbol P a)).graph :=
  (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr (energyKineticComponent_ae P a x)

def energyKineticInput (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) :
    (Energy.Domains.multiplier (energyKineticSymbol P a)).domain :=
  ⟨Energy.embedding P x,(Energy.Domains.multiplier _).mem_domain_of_mem_graph (energyKineticComponent_graph P a x)⟩

theorem energyKineticComponent_eq_multiplier (P : Fock.Momentum) (a : Fin 3) (x : EnergySpace P) :
    Energy.Domains.multiplier (energyKineticSymbol P a) (energyKineticInput P a x) = energyKineticComponent P a x :=
  (Energy.Domains.multiplier _).mem_graph_snd_inj
    ((Energy.Domains.multiplier _).mem_graph (energyKineticInput P a x)) (energyKineticComponent_graph P a x) rfl

theorem energyKineticComponent_core (P : Fock.Momentum) (a : Fin 3) (u : Fock.Core.domain) :
    energyKineticComponent P a (Fock.Core.energyLift P u) = coreKineticComponent P a u := by
  have h := energyKineticComponent_graph P a (Fock.Core.energyLift P u)
  rw [Fock.Core.energyLift_embedding] at h
  exact (Energy.Domains.multiplier _).mem_graph_snd_inj h (coreKineticComponent_graph P a u) rfl

end WeakCoupling.Interaction.Bounds
