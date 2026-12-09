module

public import WeakCoupling.Energy.Domains.WeightedReflection

/-!
# Energy Maps

Exact reflection of the free energy coordinates, on the same canonical physical Fock
carrier. Interaction and operator symmetries are separate.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem totalMomentum_negation (n : ℕ) (k : Fock.Configuration n) :
    Fock.sectorMomentum n (fun i => -k i) = -Fock.sectorMomentum n k := by
  simp only [Fock.sectorMomentum, Finset.sum_neg_distrib]

theorem freeSymbol_negation (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    Froehlich.Fiber.freeSymbol (-P) n (fun i => -k i) = Froehlich.Fiber.freeSymbol P n k := by
  unfold Froehlich.Fiber.freeSymbol
  rw [totalMomentum_negation]
  have he : -Fock.sectorMomentum n k - (-P) = -(Fock.sectorMomentum n k - P) := by module
  rw [he, norm_neg]

theorem energyWeight_negation (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    Froehlich.Fiber.energyWeight (-P) n (fun i => -k i) = Froehlich.Fiber.energyWeight P n k := by
  simp only [Froehlich.Fiber.energyWeight, freeSymbol_negation]

theorem operatorGraphWeight_negation (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    Froehlich.Fiber.graphWeight (-P) n (fun i => -k i) = Froehlich.Fiber.graphWeight P n k := by
  simp only [Froehlich.Fiber.graphWeight, freeSymbol_negation]

def energyReflection (P : Fock.Momentum) : EnergySpace P ≃ₗᵢ[ℂ] EnergySpace (-P) :=
  ((Froehlich.Fiber.energyCoordinates P).trans Energy.Domains.reflectionEquiv).trans (Froehlich.Fiber.energyCoordinates (-P)).symm

theorem energyReflection_coordinates (P : Fock.Momentum) (u : EnergySpace P) :
    Froehlich.Fiber.energyCoordinates (-P) (energyReflection P u) = Energy.Domains.reflection (Froehlich.Fiber.energyCoordinates P u) := by
  change Froehlich.Fiber.energyCoordinates (-P) ((Froehlich.Fiber.energyCoordinates (-P)).symm
    (Energy.Domains.reflectionEquiv (Froehlich.Fiber.energyCoordinates P u))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem energyReflection_intertwines (P : Fock.Momentum) (u : EnergySpace P) :
    Energy.embedding (-P) (energyReflection P u) = Energy.Domains.reflection (Energy.embedding P u) := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have ht := Energy.embedding_weighted_ae (-P) (energyReflection P u) n
  rw [energyReflection_coordinates] at ht
  have hs := (Energy.Domains.configurationNegation_preserving n).quasiMeasurePreserving.ae
    (Energy.embedding_weighted_ae P u n)
  filter_upwards [ht, hs, Energy.Domains.reflection_physical (Froehlich.Fiber.energyCoordinates P u) n,
    Energy.Domains.reflection_physical (Energy.embedding P u) n] with k ht hs hf hu
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight (-P) n k))))
  have hr : Froehlich.Fiber.energyWeight (-P) n k = Froehlich.Fiber.energyWeight P n (fun i => -k i) := by
    simpa only [neg_neg] using energyWeight_negation P n (fun i => -k i)
  simp only [smul_eq_mul] at ht hs
  rw [ht, hf, hu, hr]
  exact hs.symm

theorem energyReflection_norm (P : Fock.Momentum) (u : EnergySpace P) :
    ‖energyReflection P u‖ = ‖u‖ := (energyReflection P).norm_map u

end WeakCoupling.Symmetry
