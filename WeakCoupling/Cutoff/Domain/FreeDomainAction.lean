module

public import WeakCoupling.Cutoff.Domain.OperatorEquality

/-!
# Cutoff action on the free operator domain

A free-domain vector has a canonical energy-coordinate representative. On this vector
the cutoff Hamiltonian acts as the sum of the free operator and the regularized field.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

def freeDomainEnergyCoordinate (P : Fock.Momentum) (u : (Energy.freeOperator P).domain) : EnergySpace P :=
  (Energy.embedding P).adjoint (Energy.freeOperator P u+(u : Fock.Space))

theorem freeDomainEnergyCoordinate_physical (P : Fock.Momentum) (u : (Energy.freeOperator P).domain) :
    Energy.embedding P (freeDomainEnergyCoordinate P u)=(u : Fock.Space) :=
  Energy.Domains.freeOperator_graph_energyLift P u (Energy.freeOperator P u) ((Energy.freeOperator P).mem_graph u)

theorem freeDomain_action (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u : (Energy.freeOperator P).domain) :
    Hamiltonian.cutoff g P Λ ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩=
      Energy.freeOperator P u+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
        (freeDomainEnergyCoordinate P u) := by
  obtain ⟨x,hx,hgraph⟩ := freeGraph_cutoffGraph g P Λ u (Energy.freeOperator P u)
    ((Energy.freeOperator P).mem_graph u)
  have hxeq : x=freeDomainEnergyCoordinate P u := by
    apply Energy.embedding_injective P
    rw [hx,freeDomainEnergyCoordinate_physical]
  rw [hxeq] at hgraph
  exact (Hamiltonian.cutoff g P Λ).mem_graph_snd_inj
    ((Hamiltonian.cutoff g P Λ).mem_graph
      ⟨(u : Fock.Space),freeDomain_subset_domain g P Λ u.property⟩) hgraph rfl

end WeakCoupling.Cutoff.Domain
