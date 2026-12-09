module

public import WeakCoupling.Hamiltonian.Basic
public import WeakCoupling.Interaction.Bounds.CoreForms

/-!
# The cutoff Hamiltonian on core vectors

The weak free and cutoff-interaction equations identify the cutoff Hamiltonian on the
bounded-momentum core. Its graph and action are the free action plus the regularized
field action.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreFreeInput (P : Fock.Momentum) (u : Fock.Core.domain) : (Energy.freeOperator P).domain :=
  ⟨u,Fock.Core.mem_freeOperator_domain P u.property⟩

def coreFreeAction (P : Fock.Momentum) (u : Fock.Core.domain) : Fock.Space :=
  Energy.freeOperator P (coreFreeInput P u)

theorem coreFreeAction_weak (P : Fock.Momentum) (u : Fock.Core.domain) (w : EnergySpace P) :
    Energy.Domains.freeForm P w (Fock.Core.energyLift P u) = ⟪Energy.embedding P w,coreFreeAction P u⟫_ℂ := by
  obtain ⟨x,hx,hweak⟩ := (Energy.Domains.freeOperator_graph_weak_iff P _ _).mp
    ((Energy.freeOperator P).mem_graph (coreFreeInput P u))
  have he : x = Fock.Core.energyLift P u :=
    Energy.embedding_injective P (hx.trans (Fock.Core.energyLift_embedding P u).symm)
  rw [he] at hweak
  exact hweak w

theorem cutoffInteractionForm_core_second (g : ℝ) (P : Fock.Momentum)
    (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain) (w : EnergySpace P) :
    Interaction.cutoffForm g Λ.val Λ.property P w (Fock.Core.energyLift P u) =
      ⟪Energy.embedding P w,Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u)⟫_ℂ := by
  rw [Interaction.cutoffForm_apply,Interaction.Bounds.coreEnergyNumberCoordinates_eq,← Fock.Field.fieldRestriction_eq_ordinaryField]

def coreCutoffAction (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) : Fock.Space :=
  coreFreeAction P u + Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u)

theorem coreCutoffAction_weak (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) (w : EnergySpace P) :
    (Hamiltonian.form g P (some Λ)).form w (Fock.Core.energyLift P u) =
      ⟪Energy.embedding P w,coreCutoffAction g P Λ u⟫_ℂ := by
  rw [Hamiltonian.form_cutoff_apply,coreFreeAction_weak,cutoffInteractionForm_core_second]
  exact (inner_add_right _ _ _).symm

/-- The full energy-test equation constructs operator-domain membership
and its action; no core equality is assumed as an interface hypothesis. -/
theorem cutoffHamiltonian_core_graph (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) :
    ((u : Fock.Space),coreCutoffAction g P Λ u) ∈ (Hamiltonian.cutoff g P Λ).graph := by
  obtain ⟨hm,hact⟩ := MathPhys.CoerciveForm.associatedOperator_domain_of_equation
    (Hamiltonian.form g P (some Λ)) (Fock.Core.energyLift P u) (coreCutoffAction g P Λ u)
    (coreCutoffAction_weak g P Λ u)
  apply (Hamiltonian.cutoff g P Λ).mem_graph_iff.mpr
  exact ⟨⟨Energy.embedding P (Fock.Core.energyLift P u),hm⟩,Fock.Core.energyLift_embedding P u,hact⟩

theorem cutoffHamiltonian_core_domain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    Fock.Core.domain ≤ (Hamiltonian.cutoff g P Λ).domain := by
  intro u hu
  exact (Hamiltonian.cutoff g P Λ).mem_domain_of_mem_graph (cutoffHamiltonian_core_graph g P Λ ⟨u,hu⟩)

def coreCutoffInput (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) : (Hamiltonian.cutoff g P Λ).domain :=
  ⟨u,cutoffHamiltonian_core_domain g P Λ u.property⟩

theorem cutoffHamiltonian_core_action (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) :
    Hamiltonian.cutoff g P Λ (coreCutoffInput g P Λ u) =
      Energy.freeOperator P (coreFreeInput P u) +
        Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Fock.Core.numberLift u) :=
  (Hamiltonian.cutoff g P Λ).mem_graph_snd_inj
    ((Hamiltonian.cutoff g P Λ).mem_graph (coreCutoffInput g P Λ u))
    (cutoffHamiltonian_core_graph g P Λ u) rfl

end WeakCoupling.Fock.Commutators
