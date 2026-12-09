module

public import WeakCoupling.Symmetry.EnergyMaps
public import WeakCoupling.Energy.Domains.WeightedConjugationMap

/-!
# Conjugation

Conjugation on the canonical free energy coordinates.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

def energyConjugationLinear (P : Fock.Momentum) : EnergySpace P →ₗ⋆[ℂ] EnergySpace P where
  toFun u := (Froehlich.Fiber.energyCoordinates P).symm (Energy.Domains.conjugation (Froehlich.Fiber.energyCoordinates P u))
  map_add' u v := by
    apply (Froehlich.Fiber.energyCoordinates P).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_add, Energy.Domains.conjugation_add, map_add]
    simp only [LinearIsometryEquiv.apply_symm_apply]
  map_smul' c u := by
    apply (Froehlich.Fiber.energyCoordinates P).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, Energy.Domains.conjugation_smul, map_smul]
    simp only [LinearIsometryEquiv.apply_symm_apply]

def energyConjugation (P : Fock.Momentum) : EnergySpace P →ₗᵢ⋆[ℂ] EnergySpace P where
  toLinearMap := energyConjugationLinear P
  norm_map' u := by
    change ‖(Froehlich.Fiber.energyCoordinates P).symm (Energy.Domains.conjugation (Froehlich.Fiber.energyCoordinates P u))‖ = _
    rw [LinearIsometryEquiv.norm_map, Energy.Domains.conjugation_norm, LinearIsometryEquiv.norm_map]

theorem energyConjugation_coordinates (P : Fock.Momentum) (u : EnergySpace P) :
    Froehlich.Fiber.energyCoordinates P (energyConjugation P u) = Energy.Domains.conjugation (Froehlich.Fiber.energyCoordinates P u) :=
  (Froehlich.Fiber.energyCoordinates P).apply_symm_apply _

theorem energyConjugation_involutive (P : Fock.Momentum) : Function.Involutive (energyConjugation P) := by
  intro u
  apply (Froehlich.Fiber.energyCoordinates P).injective
  rw [energyConjugation_coordinates, energyConjugation_coordinates, Energy.Domains.conjugation_involutive]

theorem energyConjugation_intertwines (P : Fock.Momentum) (u : EnergySpace P) :
    Energy.embedding P (energyConjugation P u) = Energy.Domains.conjugation (Energy.embedding P u) := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have ht := Energy.embedding_weighted_ae P (energyConjugation P u) n
  rw [energyConjugation_coordinates] at ht
  filter_upwards [ht, Energy.embedding_weighted_ae P u n,
    Energy.Domains.conjugation_physical (Froehlich.Fiber.energyCoordinates P u) n,
    Energy.Domains.conjugation_physical (Energy.embedding P u) n] with k ht hu hf hv
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n k))))
  simp only [smul_eq_mul] at ht hu
  rw [ht, hf, ← hu, hv, map_mul, Complex.conj_ofReal]

theorem energyConjugation_norm (P : Fock.Momentum) (u : EnergySpace P) :
    ‖energyConjugation P u‖ = ‖u‖ := (energyConjugation P).norm_map u

end WeakCoupling.Symmetry
