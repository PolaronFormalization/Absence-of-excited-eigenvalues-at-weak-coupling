module

public import WeakCoupling.Cutoff.Domain
public import WeakCoupling.Fock.Commutators.ProjectedCore
public import WeakCoupling.Fock.Annihilation.Sections

/-!
# Bounded cutoff action on the free graph

The cutoff field acts boundedly from the free operator graph domain into Fock space.
This controls the shifted Hamiltonian outputs of graph-norm approximations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.PullThrough.Operator

def freeGraphInput (P : Fock.Momentum) (x : Energy.GraphSpace P) : (Energy.freeOperator P).domain :=
  ⟨Energy.graphEmbedding P x,Energy.graphEmbedding_mem_domain P x⟩

theorem freeGraphInput_coordinate (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    (Energy.graphCoordinates P).symm (Energy.graphWeightOperator P (freeGraphInput P x)) = x := by
  apply Energy.graphEmbedding_injective P
  exact Energy.graphEmbedding_product P (freeGraphInput P x)

theorem freeGraphInput_action (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Energy.freeOperator P (freeGraphInput P x) = Energy.freeActionOnGraph P x := by
  change Energy.freeActionOnGraph P
    ((Energy.graphCoordinates P).symm (Energy.graphWeightOperator P (freeGraphInput P x))) = _
  rw [freeGraphInput_coordinate]

theorem freeGraphNumberCoordinates_freeEnergy (P : Fock.Momentum) (x : Energy.GraphSpace P) :
    Fock.Annihilation.numberCoordinates P x = Energy.numberCoordinates P
      (Cutoff.Domain.freeDomainEnergyCoordinate P (freeGraphInput P x)) := by
  apply Fock.numberFormEmbedding_injective
  rw [Fock.Annihilation.numberCoordinates_embedding,Energy.numberCoordinates_intertwines,
    Cutoff.Domain.freeDomainEnergyCoordinate_physical]
  rfl

def cutoffFreeGraphAction (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    Energy.GraphSpace P →L[ℂ] Fock.Space :=
  Energy.freeActionOnGraph P + (Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).comp
    (Fock.Annihilation.numberCoordinates P)

theorem cutoffFreeGraphAction_eq_hamiltonian (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (x : Energy.GraphSpace P) :
    Hamiltonian.cutoff g P Λ
      ⟨Energy.graphEmbedding P x,Cutoff.Domain.freeDomain_subset_domain g P Λ (freeGraphInput P x).property⟩ =
        cutoffFreeGraphAction g P Λ x := by
  have h := Cutoff.Domain.freeDomain_action g P Λ (freeGraphInput P x)
  rw [freeGraphInput_action] at h
  change _ = Energy.freeActionOnGraph P x + Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
    (Fock.Annihilation.numberCoordinates P x)
  rw [freeGraphNumberCoordinates_freeEnergy]
  exact h

theorem cutoffFreeGraphAction_core (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : Fock.Core.domain) :
    cutoffFreeGraphAction g P Λ (Fock.Core.graphLift P u) = Fock.Commutators.coreCutoffAction g P Λ u := by
  have h := cutoffFreeGraphAction_eq_hamiltonian g P Λ (Fock.Core.graphLift P u)
  have hg := (Hamiltonian.cutoff g P Λ).mem_graph
    ⟨Energy.graphEmbedding P (Fock.Core.graphLift P u),
      Cutoff.Domain.freeDomain_subset_domain g P Λ (freeGraphInput P (Fock.Core.graphLift P u)).property⟩
  rw [h] at hg
  change (Energy.graphEmbedding P (Fock.Core.graphLift P u),
    cutoffFreeGraphAction g P Λ (Fock.Core.graphLift P u)) ∈ (Hamiltonian.cutoff g P Λ).graph at hg
  rw [Fock.Core.graphLift_embedding] at hg
  exact (Hamiltonian.cutoff g P Λ).mem_graph_snd_inj hg (Fock.Commutators.cutoffHamiltonian_core_graph g P Λ u) rfl

def cutoffShiftFreeGraphAction (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) : Energy.GraphSpace P →L[ℂ] Fock.Space :=
  (Fock.highSectorProjection n).comp (cutoffFreeGraphAction g P Λ) -
    ((e-1+(n : ℝ) : ℝ) : ℂ) • Energy.graphEmbedding P

theorem cutoffShiftFreeGraphAction_core (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain) :
    cutoffShiftFreeGraphAction g P n Λ e (Fock.Core.graphLift P u) =
      (Fock.Commutators.coreProjectedCutoffShiftAction g P n Λ e u : Fock.Space) := by
  change Fock.highSectorProjection n (cutoffFreeGraphAction g P Λ (Fock.Core.graphLift P u)) -
    ((e-1+(n : ℝ) : ℝ) : ℂ) • Energy.graphEmbedding P (Fock.Core.graphLift P u) = _
  rw [cutoffFreeGraphAction_core,Fock.Core.graphLift_embedding]
  rfl

end WeakCoupling.PullThrough.Operator
