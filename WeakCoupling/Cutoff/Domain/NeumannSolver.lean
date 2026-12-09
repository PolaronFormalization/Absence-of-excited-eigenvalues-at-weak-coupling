module

public import WeakCoupling.Cutoff.Domain.RelativeField
public import WeakCoupling.Cutoff.Domain.FreeDomainInclusion
public import WeakCoupling.Cutoff.Domain.FreeGraph
public import WeakCoupling.Analysis.Operators.Inverse

/-!
# Solving the shifted cutoff equation

The relative-field contraction has a Neumann inverse. Composing it with the shifted free
inverse constructs a solution in the free domain and verifies its cutoff-operator graph
and shifted equation.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Domain

variable (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) (c : ℝ) (hc : 1 ≤ c)

def shiftFactorInverse : Fock.Space →L[ℂ] Fock.Space :=
  Analysis.Operators.neumannInverse (-(freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)))

def shiftSolution (z : Fock.Space) : Fock.Space :=
  freeShiftInverse P c hc (shiftFactorInverse g P Λ c hc z)

theorem shiftSolution_mem_free (z : Fock.Space) :
    shiftSolution g P Λ c hc z ∈ (Energy.freeOperator P).domain :=
  freeShiftInverse_mem_free_domain P c hc _

variable (hsmall : ‖freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)‖<1/2)
include hsmall

theorem shiftFactorInverse_right :
    (1+freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))*
      shiftFactorInverse g P Λ c hc=1 := by
  have hn : ‖-(freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))‖<1 :=
    (ContinuousLinearMap.opNorm_neg _).trans_lt (hsmall.trans (by norm_num))
  simpa only [shiftFactorInverse,sub_neg_eq_add] using
    Analysis.Operators.neumannInverse_right (-(freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))) hn

theorem shiftSolution_graph (z : Fock.Space) :
    (shiftSolution g P Λ c hc z,z-(c : ℂ) • shiftSolution g P Λ c hc z) ∈
      (Hamiltonian.cutoff g P Λ).graph := by
  let y := shiftFactorInverse g P Λ c hc z
  let u := freeShiftInverse P c hc y
  obtain ⟨x,hx,hgraph⟩ := freeGraph_cutoffGraph g P Λ u (y-(c : ℂ) • u)
    (freeShiftInverse_free_graph P c hc y)
  have hx' : x=freeShiftEnergyInverse P c hc y := by
    apply Energy.embedding_injective P
    rw [hx,freeShiftEnergyInverse_physical]
  rw [hx'] at hgraph
  have hfactor := congrArg (fun T : Fock.Space →L[ℂ] Fock.Space => T z)
    (shiftFactorInverse_right g P Λ c hc hsmall)
  change y+freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y=z at hfactor
  have he : y-(c : ℂ) • u+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)
      (freeShiftEnergyInverse P c hc y)=z-(c : ℂ) • u := by
    change y-(c : ℂ) • u+freeShiftRelativeField P c hc (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y=_
    rw [←hfactor]
    abel
  rw [he] at hgraph
  exact hgraph

theorem shiftSolution_mem_cutoff (z : Fock.Space) :
    shiftSolution g P Λ c hc z ∈ (Hamiltonian.cutoff g P Λ).domain :=
  (Hamiltonian.cutoff g P Λ).mem_domain_of_mem_graph (shiftSolution_graph g P Λ c hc hsmall z)

theorem shiftSolution_equation (z : Fock.Space) :
    Hamiltonian.cutoff g P Λ ⟨shiftSolution g P Λ c hc z,shiftSolution_mem_cutoff g P Λ c hc hsmall z⟩+
      (c : ℂ) • shiftSolution g P Λ c hc z=z := by
  have he := (Hamiltonian.cutoff g P Λ).mem_graph_snd_inj
    ((Hamiltonian.cutoff g P Λ).mem_graph ⟨shiftSolution g P Λ c hc z,shiftSolution_mem_cutoff g P Λ c hc hsmall z⟩)
    (shiftSolution_graph g P Λ c hc hsmall z) rfl
  rw [he,sub_add_cancel]

end WeakCoupling.Cutoff.Domain
