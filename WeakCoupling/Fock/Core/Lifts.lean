module

public import WeakCoupling.Fock.Core.Polynomials
public import WeakCoupling.Fock.Core.EnergyDensity
public import WeakCoupling.Fock.Core.Selections

/-!
# Core vectors in energy and graph coordinates

Every bounded-momentum core vector has a unique lift to the fiber energy space and the
free graph space. These linear lifts have the expected physical images and dense ranges.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace WeakCoupling.Fock.Core

def energyLift (P : Fock.Momentum) : domain →ₗ[ℂ] EnergySpace P :=
  (Energy.Domains.energyWeightedGraph P).product.comp
    (Submodule.inclusion (mem_energyWeightOperator_domain P))

theorem energyLift_embedding (P : Fock.Momentum) (u : domain) :
    Energy.embedding P (energyLift P u) = (u : Fock.Space) :=
  (Energy.Domains.energyWeightedGraph P).embedding_product _

theorem energyLift_range (P : Fock.Momentum) : Set.range (energyLift P) =
    {x : EnergySpace P | Energy.embedding P x ∈ domain} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    simpa only [Set.mem_ofPred_eq, energyLift_embedding] using u.property
  · intro hx
    refine ⟨⟨Energy.embedding P x,hx⟩,?_⟩
    apply Energy.embedding_injective P
    exact energyLift_embedding P _

theorem energyLift_denseRange (P : Fock.Momentum) : DenseRange (energyLift P) := by
  change Dense (Set.range (energyLift P))
  rw [energyLift_range]
  exact energyCore_dense P

def graphLift (P : Fock.Momentum) : domain →ₗ[ℂ] Energy.GraphSpace P :=
  (Energy.graphCoordinates P).symm.toLinearMap.comp
    ((Energy.graphWeightOperator P).toFun.comp
      (Submodule.inclusion (mem_freeOperator_domain P)))

theorem graphLift_embedding (P : Fock.Momentum) (u : domain) :
    Energy.graphEmbedding P (graphLift P u) = (u : Fock.Space) :=
  Energy.graphEmbedding_product P _

theorem graphLift_range (P : Fock.Momentum) : Set.range (graphLift P) =
    {x : Energy.GraphSpace P | Energy.graphEmbedding P x ∈ domain} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    simpa only [Set.mem_ofPred_eq, graphLift_embedding] using u.property
  · intro hx
    refine ⟨⟨Energy.graphEmbedding P x,hx⟩,?_⟩
    apply Energy.graphEmbedding_injective P
    exact graphLift_embedding P _

theorem graphLift_denseRange (P : Fock.Momentum) : DenseRange (graphLift P) := by
  change Dense (Set.range (graphLift P))
  rw [graphLift_range]
  exact freeOperatorCore_dense P

end WeakCoupling.Fock.Core
