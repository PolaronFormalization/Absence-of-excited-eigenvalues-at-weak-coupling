module

public import WeakCoupling.Cutoff.Domain.FreeDomainInclusion
public import WeakCoupling.Hamiltonian.CompressionAction

/-!
# The free graph in the high-sector compression

Projection identities for high-energy test vectors restrict the cutoff form equation to
the high sectors. A free high-sector graph therefore defines a graph of the compressed
cutoff operator.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Domain

theorem highEnergy_test_projection_pairing (P : Fock.Momentum) (n : ℕ)
    (w : Hamiltonian.HighEnergySpace P n) (q : Fock.Space) :
    ⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highSectorProject n q⟫_ℂ=
      ⟪Energy.embedding P (w : EnergySpace P),q⟫_ℂ := by
  change ⟪(Hamiltonian.highEnergyEmbedding P n w : Fock.Space),Fock.highSectorProjection n q⟫_ℂ=_
  rw [←Fock.highSectorProjection_pairing]
  rw [(Hamiltonian.highSector_mem_iff n (Hamiltonian.highEnergyEmbedding P n w)).mp (Hamiltonian.highEnergyEmbedding P n w).property]
  rw [Hamiltonian.highEnergyEmbedding_apply]

theorem highFreeGraph_cutoffGraph (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (u f : Hamiltonian.HighSectorSpace n)
    (hfree : ((u : Fock.Space),(f : Fock.Space)) ∈ (Energy.freeOperator P).graph) :
    ∃ x : Hamiltonian.HighEnergySpace P n, Hamiltonian.highEnergyEmbedding P n x=u ∧
      (u,Hamiltonian.highSectorProject n ((f : Fock.Space)+
        Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (x : EnergySpace P))) ∈
          (Hamiltonian.compressed g P n (some Λ)).graph := by
  obtain ⟨x,hx,hweak⟩ := (Energy.Domains.freeOperator_graph_weak_iff P u f).mp hfree
  have hxh : x ∈ Hamiltonian.HighEnergySpace P n := by
    apply (Hamiltonian.highEnergy_mem_iff P n x).mpr
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines,hx]
    exact (Hamiltonian.highSector_mem_iff n u).mp u.property
  let X : Hamiltonian.HighEnergySpace P n := ⟨x,hxh⟩
  have hX : Hamiltonian.highEnergyEmbedding P n X=u := by apply Subtype.ext; exact hx
  refine ⟨X,hX,?_⟩
  apply (Hamiltonian.compressed_graph_iff g P n (some Λ) _ _).mpr
  refine ⟨X,hX,?_⟩
  intro w
  calc
    _ = ⟪Energy.embedding P (w : EnergySpace P),(f : Fock.Space)+
        Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x⟫_ℂ := by
      rw [Hamiltonian.form_cutoff_apply,hweak (w : EnergySpace P),inner_add_right]
      change ⟪Energy.embedding P (w : EnergySpace P),(f : Fock.Space)⟫_ℂ+
        ⟪Energy.embedding P (w : EnergySpace P),Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x⟫_ℂ=_
      rfl
    _ = _ := (highEnergy_test_projection_pairing P n w _).symm

end WeakCoupling.Cutoff.Domain
