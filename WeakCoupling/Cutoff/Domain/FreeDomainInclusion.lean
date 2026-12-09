module

public import WeakCoupling.Hamiltonian.Basic
public import WeakCoupling.Energy.Domains.FreeForm

/-!
# The free domain lies in the cutoff domain

For a vector in the free operator domain, the regularized field and free action satisfy
the cutoff form equation. The representation theorem therefore places that vector in the
cutoff Hamiltonian domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Domain

theorem freeGraph_cutoffGraph (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (u f : Fock.Space) (hfree : (u,f) ∈ (Energy.freeOperator P).graph) :
    ∃ x : EnergySpace P, Energy.embedding P x=u ∧
      (u,f+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x) ∈ (Hamiltonian.cutoff g P Λ).graph := by
  obtain ⟨x,hx,hweak⟩ := (Energy.Domains.freeOperator_graph_weak_iff P u f).mp hfree
  have hcut : ∀ w : EnergySpace P, (Hamiltonian.form g P (some Λ)).form w x =
      ⟪Energy.embedding P w,f+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x⟫_ℂ := by
    intro w
    rw [Hamiltonian.form_cutoff_apply,hweak w,inner_add_right]
    change ⟪Energy.embedding P w,f⟫_ℂ+
      ⟪Energy.embedding P w,Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x⟫_ℂ = _
    rfl
  have hd := MathPhys.CoerciveForm.associatedOperator_domain_of_equation (Hamiltonian.form g P (some Λ)) x
    (f+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) x) hcut
  refine ⟨x,hx,?_⟩
  rw [←hx]
  exact (Hamiltonian.cutoff g P Λ).mem_graph_iff.mpr
    ⟨⟨Energy.embedding P x,hd.choose⟩,rfl,hd.choose_spec⟩

theorem freeDomain_subset_domain (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    (Energy.freeOperator P).domain ≤ (Hamiltonian.cutoff g P Λ).domain := by
  intro u hu
  obtain ⟨x,hx,hgraph⟩ := freeGraph_cutoffGraph g P Λ u
    (Energy.freeOperator P ⟨u,hu⟩) ((Energy.freeOperator P).mem_graph ⟨u,hu⟩)
  exact (Hamiltonian.cutoff g P Λ).mem_domain_of_mem_graph hgraph

end WeakCoupling.Cutoff.Domain
