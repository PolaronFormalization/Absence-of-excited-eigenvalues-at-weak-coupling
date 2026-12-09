module

public import WeakCoupling.Cutoff.Domain.FreeDomainAction
public import WeakCoupling.Cutoff.Domain.CompressedEquality

/-!
# Compressed cutoff action on the free domain

A high-sector free-domain vector has an explicit representative in the high-energy
space. The compressed cutoff Hamiltonian acts there as the free action plus the
projected regularized field.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

def highFreeDomainInput (P : Fock.Momentum) (n : ℕ) (u : HighFreePhysicalDomain P n) :
    (Energy.freeOperator P).domain := ⟨((u : Hamiltonian.HighSectorSpace n) : Fock.Space),u.property⟩

def highFreeDomainEnergyCoordinate (P : Fock.Momentum) (n : ℕ) (u : HighFreePhysicalDomain P n) :
    Hamiltonian.HighEnergySpace P n :=
  ⟨freeDomainEnergyCoordinate P (highFreeDomainInput P n u),by
    apply (Hamiltonian.highEnergy_mem_iff P n _).mpr
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines,freeDomainEnergyCoordinate_physical]
    exact (Hamiltonian.highSector_mem_iff n (u : Hamiltonian.HighSectorSpace n)).mp (u : Hamiltonian.HighSectorSpace n).property⟩

theorem highFreeDomainEnergyCoordinate_physical (P : Fock.Momentum) (n : ℕ) (u : HighFreePhysicalDomain P n) :
    Hamiltonian.highEnergyEmbedding P n (highFreeDomainEnergyCoordinate P n u)=(u : Hamiltonian.HighSectorSpace n) := by
  apply Subtype.ext
  exact freeDomainEnergyCoordinate_physical P (highFreeDomainInput P n u)

def highFreeAction (P : Fock.Momentum) (n : ℕ) (u : HighFreePhysicalDomain P n) : Hamiltonian.HighSectorSpace n :=
  ⟨Energy.freeOperator P (highFreeDomainInput P n u),freeGraph_preserves_high P n (u : Hamiltonian.HighSectorSpace n) _
    ((Energy.freeOperator P).mem_graph (highFreeDomainInput P n u))⟩

@[simp] theorem highFreeAction_val (P : Fock.Momentum) (n : ℕ) (u : HighFreePhysicalDomain P n) :
    (highFreeAction P n u : Fock.Space)=Energy.freeOperator P (highFreeDomainInput P n u) := rfl

theorem highFreeDomain_action (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Λ : Analysis.PositiveCutoff)
    (u : HighFreePhysicalDomain P n) :
    Hamiltonian.compressed g P n (some Λ)
      ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩=
      highFreeAction P n u+Hamiltonian.highSectorProject n
        (Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
          (highFreeDomainEnergyCoordinate P n u : EnergySpace P)) := by
  have hfree : (((u : Hamiltonian.HighSectorSpace n) : Fock.Space),(highFreeAction P n u : Fock.Space)) ∈
      (Energy.freeOperator P).graph := (Energy.freeOperator P).mem_graph (highFreeDomainInput P n u)
  obtain ⟨x,hx,hgraph⟩ := highFreeGraph_cutoffGraph g P n Λ (u : Hamiltonian.HighSectorSpace n) (highFreeAction P n u) hfree
  have hxeq : x=highFreeDomainEnergyCoordinate P n u := by
    apply Hamiltonian.highEnergyEmbedding_injective P n
    rw [hx,highFreeDomainEnergyCoordinate_physical]
  rw [hxeq] at hgraph
  have hact := (Hamiltonian.compressed g P n (some Λ)).mem_graph_snd_inj
    ((Hamiltonian.compressed g P n (some Λ)).mem_graph
      ⟨(u : Hamiltonian.HighSectorSpace n),highFreeDomain_subset_domain g P n Λ u.property⟩) hgraph rfl
  have hf : Hamiltonian.highSectorProject n (highFreeAction P n u : Fock.Space)=highFreeAction P n u := by
    apply Subtype.ext
    exact (Hamiltonian.highSector_mem_iff n (highFreeAction P n u)).mp (highFreeAction P n u).property
  rw [hact,map_add,hf]

end WeakCoupling.Cutoff.Domain
