module

public import WeakCoupling.Symmetry.Conjugation

/-!
# Number Maps

The number graph coordinates inherit the same conjugation and reflection. Their
reciprocal embeddings use real sector constants.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

def numberConjugationLinear : Fock.NumberFormSpace →ₗ⋆[ℂ] Fock.NumberFormSpace where
  toFun := Energy.Domains.conjugation
  map_add' := Energy.Domains.conjugation_add
  map_smul' := Energy.Domains.conjugation_smul

def numberConjugation : Fock.NumberFormSpace →ₗᵢ⋆[ℂ] Fock.NumberFormSpace where
  toLinearMap := numberConjugationLinear
  norm_map' := Energy.Domains.conjugation_norm

def numberReflection : Fock.NumberFormSpace ≃ₗᵢ[ℂ] Fock.NumberFormSpace := Energy.Domains.reflectionEquiv

theorem numberConjugation_intertwines (u : Fock.NumberFormSpace) :
    Fock.numberFormEmbedding (numberConjugation u) = Energy.Domains.conjugation (Fock.numberFormEmbedding u) := by
  apply lp.ext
  funext n
  rw [Fock.numberFormEmbedding_sqrt_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • Energy.Domains.sectorConjugation n ((show Fock.Space from u) n) =
    Energy.Domains.sectorConjugation n (Fock.numberFormEmbedding u n)
  rw [Fock.numberFormEmbedding_sqrt_apply, Energy.Domains.sectorConjugation_smul, Complex.conj_ofReal]

theorem numberReflection_intertwines (u : Fock.NumberFormSpace) :
    Fock.numberFormEmbedding (numberReflection u) = Energy.Domains.reflection (Fock.numberFormEmbedding u) := by
  apply lp.ext
  funext n
  rw [Fock.numberFormEmbedding_sqrt_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • Energy.Domains.sectorReflection n ((show Fock.Space from u) n) =
    Energy.Domains.sectorReflection n (Fock.numberFormEmbedding u n)
  rw [Fock.numberFormEmbedding_sqrt_apply, map_smul]

theorem numberConjugation_involutive : Function.Involutive numberConjugation :=
  Energy.Domains.conjugation_involutive

theorem numberReflection_involutive : Function.Involutive numberReflection :=
  Energy.Domains.reflection_involutive

theorem energyNumberCoordinates_conjugation (P : Fock.Momentum) (u : EnergySpace P) :
    Energy.numberCoordinates P (energyConjugation P u) = numberConjugation (Energy.numberCoordinates P u) := by
  apply Fock.numberFormEmbedding_injective
  rw [Energy.numberCoordinates_intertwines, numberConjugation_intertwines,
    Energy.numberCoordinates_intertwines, energyConjugation_intertwines]

theorem energyNumberCoordinates_reflection (P : Fock.Momentum) (u : EnergySpace P) :
    Energy.numberCoordinates (-P) (energyReflection P u) = numberReflection (Energy.numberCoordinates P u) := by
  apply Fock.numberFormEmbedding_injective
  rw [Energy.numberCoordinates_intertwines, numberReflection_intertwines,
    Energy.numberCoordinates_intertwines, energyReflection_intertwines]

end WeakCoupling.Symmetry
