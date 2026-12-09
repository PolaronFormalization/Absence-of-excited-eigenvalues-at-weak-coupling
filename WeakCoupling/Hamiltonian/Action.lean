module

public import WeakCoupling.Hamiltonian.Basic

/-!
# Action

The Hamiltonian graph and domain are characterized by the weak equation against all
free-energy test vectors. The form coordinate gives its action.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

def formCoordinate (g : ℝ) (P : Fock.Momentum) (u : (hamiltonian g P).domain) : EnergySpace P :=
  (Froehlich.Signed.Fiber.form g P).formCoordinate u

theorem formCoordinate_embedding (g : ℝ) (P : Fock.Momentum) (u : (hamiltonian g P).domain) :
    Energy.embedding P (formCoordinate g P u) = (u : Fock.Space) := by
  rw [Energy.embedding_eq]
  exact (Froehlich.Signed.Fiber.form g P).formCoordinate_embedding u

theorem form_identity (g : ℝ) (P : Fock.Momentum)
    (u : (hamiltonian g P).domain) (w : EnergySpace P) :
    Energy.Domains.freeForm P w (formCoordinate g P u) +
        Interaction.form g P w (formCoordinate g P u) =
      ⟪Energy.embedding P w,hamiltonian g P u⟫_ℂ := by
  rw [Interaction.freeForm_eq, Interaction.form_eq, Energy.embedding_eq]
  exact (Froehlich.Signed.Fiber.form g P).associatedOperator_form_identity u w

theorem domain_of_equation (g : ℝ) (P : Fock.Momentum)
    (u : EnergySpace P) (f : Fock.Space)
    (h : ∀ w, Energy.Domains.freeForm P w u + Interaction.form g P w u = ⟪Energy.embedding P w,f⟫_ℂ) :
    ∃ hmem : Energy.embedding P u ∈ (hamiltonian g P).domain,
      hamiltonian g P ⟨Energy.embedding P u,hmem⟩ = f := by
  rw [← form_associatedOperator]
  exact (form g P none).associatedOperator_domain_of_equation u f h

theorem graph_iff (g : ℝ) (P : Fock.Momentum) (u f : Fock.Space) :
    (u,f) ∈ (hamiltonian g P).graph ↔
      ∃ x : EnergySpace P, Energy.embedding P x = u ∧
        ∀ w, Energy.Domains.freeForm P w x + Interaction.form g P w x = ⟪Energy.embedding P w,f⟫_ℂ := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (hamiltonian g P).mem_graph_iff'.mp h
    refine ⟨formCoordinate g P x, ?_, ?_⟩
    · exact (formCoordinate_embedding g P x).trans (congrArg Prod.fst hx)
    · intro w
      exact (form_identity g P x w).trans
        (congrArg (fun z : Fock.Space => ⟪Energy.embedding P w,z⟫_ℂ) (congrArg Prod.snd hx))
  · rintro ⟨x,hx,h⟩
    obtain ⟨hm,hv⟩ := domain_of_equation g P x f h
    exact (hamiltonian g P).mem_graph_iff.mpr ⟨⟨Energy.embedding P x,hm⟩,hx,hv⟩

end WeakCoupling.Hamiltonian
