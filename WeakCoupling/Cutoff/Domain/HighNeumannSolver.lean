module

public import WeakCoupling.Cutoff.Domain.HighRelativeField
public import WeakCoupling.Cutoff.Domain.HighFreeDomainInclusion

/-!
# The compressed shifted cutoff equation

The high-sector Neumann construction satisfies the weak and operator graph equations. It
supplies a solution in the compressed cutoff domain for each high-sector input.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Domain

variable (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Λ : Analysis.PositiveCutoff) (c : ℝ) (hc : 1 ≤ c)
    (hsmall : ‖highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)‖<1/2)
include hsmall

theorem highShiftSolution_graph (z : Hamiltonian.HighSectorSpace n) :
    (highShiftSolution g P n Λ c hc z,z-(c : ℂ) • highShiftSolution g P n Λ c hc z) ∈
      (Hamiltonian.compressed g P n (some Λ)).graph := by
  let y := highShiftFactorInverse g P n Λ c hc z
  let u := freeShiftHighInverse P c hc n y
  have hfree : ((u : Fock.Space),((y-(c : ℂ) • u : Hamiltonian.HighSectorSpace n) : Fock.Space)) ∈
      (Energy.freeOperator P).graph := freeShiftInverse_free_graph P c hc (y : Fock.Space)
  obtain ⟨x,hx,hgraph⟩ := highFreeGraph_cutoffGraph g P n Λ u (y-(c : ℂ) • u) hfree
  have hx' : x=freeShiftHighEnergyInverse P c hc n y := by
    apply Hamiltonian.highEnergyEmbedding_injective P n
    rw [hx,freeShiftHighEnergyInverse_physical]
  rw [hx'] at hgraph
  have hproj : Hamiltonian.highSectorProject n (((y-(c : ℂ) • u : Hamiltonian.HighSectorSpace n) : Fock.Space))=
      y-(c : ℂ) • u := by
    apply Subtype.ext
    exact (Hamiltonian.highSector_mem_iff n (y-(c : ℂ) • u)).mp (y-(c : ℂ) • u).property
  have hfield : Hamiltonian.highSectorProject n (Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
      (freeShiftHighEnergyInverse P c hc n y : EnergySpace P))=
      highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y := rfl
  have hfactor := congrArg (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T z)
    (highShiftFactorInverse_right g P n Λ c hc hsmall)
  change y+highShiftRelativeField P c hc n (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y=z at hfactor
  have he : Hamiltonian.highSectorProject n (((y-(c : ℂ) • u : Hamiltonian.HighSectorSpace n) : Fock.Space)+
      Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
        (freeShiftHighEnergyInverse P c hc n y : EnergySpace P))=z-(c : ℂ) • u := by
    rw [map_add,hproj,hfield,←hfactor]
    abel
  rw [he] at hgraph
  exact hgraph

theorem highShiftSolution_mem_cutoff (z : Hamiltonian.HighSectorSpace n) :
    highShiftSolution g P n Λ c hc z ∈ (Hamiltonian.compressed g P n (some Λ)).domain :=
  (Hamiltonian.compressed g P n (some Λ)).mem_domain_of_mem_graph
    (highShiftSolution_graph g P n Λ c hc hsmall z)

theorem highShiftSolution_equation (z : Hamiltonian.HighSectorSpace n) :
    Hamiltonian.compressed g P n (some Λ)
      ⟨highShiftSolution g P n Λ c hc z,highShiftSolution_mem_cutoff g P n Λ c hc hsmall z⟩+
      (c : ℂ) • highShiftSolution g P n Λ c hc z=z := by
  have he := (Hamiltonian.compressed g P n (some Λ)).mem_graph_snd_inj
    ((Hamiltonian.compressed g P n (some Λ)).mem_graph
      ⟨highShiftSolution g P n Λ c hc z,highShiftSolution_mem_cutoff g P n Λ c hc hsmall z⟩)
    (highShiftSolution_graph g P n Λ c hc hsmall z) rfl
  rw [he,sub_add_cancel]

end WeakCoupling.Cutoff.Domain
