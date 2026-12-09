module

public import WeakCoupling.Hamiltonian.CompressionAction
public import WeakCoupling.Fock.Commutators.CutoffAction

/-!
# Compression Core

Finite-cutoff core vectors belong to the compressed operator with the projected full
cutoff action.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

def coreHighEnergyLift (P : Fock.Momentum) (n : ℕ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ HighSectorSpace n) : HighEnergySpace P n :=
  ⟨Fock.Core.energyLift P u, (highEnergy_mem_iff P n _).mpr (by
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines, Fock.Core.energyLift_embedding]
    exact (highSector_mem_iff n u).mp hu)⟩

theorem coreHighEnergyLift_embedding (P : Fock.Momentum) (n : ℕ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ HighSectorSpace n) :
    highEnergyEmbedding P n (coreHighEnergyLift P n u hu) = ⟨(u : Fock.Space),hu⟩ := by
  apply Subtype.ext
  exact Fock.Core.energyLift_embedding P u

theorem compressedCutoff_core_weak (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ HighSectorSpace n) (w : HighEnergySpace P n) :
    (form g P (some Λ)).form w (coreHighEnergyLift P n u hu) =
      ⟪highEnergyEmbedding P n w,highSectorProject n (Fock.Commutators.coreCutoffAction g P Λ u)⟫_ℂ := by
  change (form g P (some Λ)).form (w : EnergySpace P) (Fock.Core.energyLift P u) =
    ⟪Energy.embedding P w,Fock.highSectorProjection n (Fock.Commutators.coreCutoffAction g P Λ u)⟫_ℂ
  have hp : Fock.highSectorProjection n (Energy.embedding P w) = Energy.embedding P w :=
    (highSector_mem_iff n _).mp (highEnergyEmbedding P n w).property
  have hi := Fock.highSectorProjection_pairing n (Energy.embedding P w) (Fock.Commutators.coreCutoffAction g P Λ u)
  rw [hp] at hi
  exact (Fock.Commutators.coreCutoffAction_weak g P Λ u w).trans hi

theorem compressedCutoff_core_graph (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ HighSectorSpace n) :
    ((⟨(u : Fock.Space),hu⟩ : HighSectorSpace n),
      highSectorProject n (Fock.Commutators.coreCutoffAction g P Λ u)) ∈ (compressed g P n (some Λ)).graph := by
  obtain ⟨hm,hv⟩ := compressed_domain_of_equation g P n (some Λ)
    (coreHighEnergyLift P n u hu) (highSectorProject n (Fock.Commutators.coreCutoffAction g P Λ u))
    (compressedCutoff_core_weak g P n Λ u hu)
  exact (compressed g P n (some Λ)).mem_graph_iff.mpr
    ⟨⟨highEnergyEmbedding P n (coreHighEnergyLift P n u hu),hm⟩,
      coreHighEnergyLift_embedding P n u hu,hv⟩

end WeakCoupling.Hamiltonian
