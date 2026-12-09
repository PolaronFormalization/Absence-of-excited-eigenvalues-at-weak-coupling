module

public import WeakCoupling.Fock.Commutators.FreeShift

/-!
# The cutoff Hamiltonian preserves the core

The ultraviolet cutoff gives bounded momentum support to the smearing function.
Creation, annihilation, and the free action therefore preserve the bounded-momentum
core, giving a core-valued cutoff Hamiltonian action.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem cutoffFormFactorL2_support_nat (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (S : ℕ) (hS : max 1 Λ.val ≤ (S : ℝ)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → Interaction.cutoffFormFactorL2 g Λ.val Λ.property k = 0 := by
  filter_upwards [Interaction.cutoffFormFactorL2_ae g Λ.val Λ.property] with k hk
  intro hout
  have hΛS : Λ.val ≤ (S : ℝ) := (le_max_right 1 Λ.val).trans hS
  have hn : ¬‖k‖ ≤ Λ.val := not_le.mpr (hΛS.trans_lt hout)
  rw [hk]
  simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_right hn,Complex.ofReal_zero]

theorem fieldRestriction_preserves_core (f : Fock.OneParticleSpace) (u : Fock.Core.domain)
    (S : ℕ) (hS : 1 ≤ S)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0) :
    Fock.Field.fieldRestriction f (Fock.Core.numberLift u) ∈ Fock.Core.domain := by
  change Fock.Field.annihilationRestriction f (Fock.Core.numberLift u) + Fock.Field.creationRestriction f (Fock.Core.numberLift u) ∈ Fock.Core.domain
  exact Fock.Core.domain.add_mem (Fock.Core.annihilation_mem f u)
    (Fock.Core.creation_mem f u S hS hf)

theorem coreCutoffAction_preserves_core (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) : coreCutoffAction g P Λ u ∈ Fock.Core.domain := by
  obtain ⟨S,hS⟩ := exists_nat_ge (max 1 Λ.val)
  have hSpos : 1 ≤ S := by exact_mod_cast ((le_max_left 1 Λ.val).trans hS)
  exact Fock.Core.domain.add_mem (coreFreeActionCore P u).property
    (fieldRestriction_preserves_core (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) u S hSpos
      (cutoffFormFactorL2_support_nat g Λ S hS))

def coreCutoffActionCore (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨coreCutoffAction g P Λ u,coreCutoffAction_preserves_core g P Λ u⟩

theorem cutoffHamiltonian_core_action_core (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) :
    Hamiltonian.cutoff g P Λ (coreCutoffInput g P Λ u) = (coreCutoffActionCore g P Λ u : Fock.Space) :=
  cutoffHamiltonian_core_action g P Λ u

end WeakCoupling.Fock.Commutators
