module

public import WeakCoupling.Symmetry.ShiftedForms

/-!
# Hamiltonian

Hamiltonian graph transport from its full weak-domain characterization.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem energyReflection_symm_intertwines (P : Fock.Momentum) (w : EnergySpace (-P)) :
    Energy.embedding P ((energyReflection P).symm w) = Energy.Domains.reflection (Energy.embedding (-P) w) := by
  have h := energyReflection_intertwines P ((energyReflection P).symm w)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  have he := congrArg Energy.Domains.reflection h
  rw [Energy.Domains.reflection_involutive] at he
  exact he.symm

theorem fockConjugation_inner_flip (u v : Fock.Space) :
    (starRingEnd ℂ) ⟪Energy.Domains.conjugation u,v⟫_ℂ = ⟪u,Energy.Domains.conjugation v⟫_ℂ := by
  have h := fockConjugation_inner u (Energy.Domains.conjugation v)
  rw [Energy.Domains.conjugation_involutive] at h
  rw [h,starRingEnd_self_apply]

theorem fockReflection_inner_flip (u v : Fock.Space) :
    ⟪Energy.Domains.reflection u,v⟫_ℂ = ⟪u,Energy.Domains.reflection v⟫_ℂ := by
  have h := Energy.Domains.reflectionEquiv.inner_map_map u (Energy.Domains.reflection v)
  change ⟪Energy.Domains.reflection u,Energy.Domains.reflection (Energy.Domains.reflection v)⟫_ℂ = _ at h
  rw [Energy.Domains.reflection_involutive] at h
  exact h

theorem fiberHamiltonian_graph_conjugation (g : ℝ) (P : Fock.Momentum) (u f : Fock.Space)
    (h : (u,f) ∈ (hamiltonian g P).graph) :
    (Energy.Domains.conjugation u,Energy.Domains.conjugation f) ∈ (hamiltonian g P).graph := by
  obtain ⟨x,hx,hw⟩ := (Hamiltonian.graph_iff g P u f).mp h
  apply (Hamiltonian.graph_iff g P _ _).mpr
  refine ⟨energyConjugation P x,by rw [energyConjugation_intertwines,hx],?_⟩
  intro w
  have hc := fiberTotalForm_conjugation g P (energyConjugation P w) x
  rw [energyConjugation_involutive P w] at hc
  have ht := hw (energyConjugation P w)
  rw [energyConjugation_intertwines] at ht
  change (Hamiltonian.form g P none).form w (energyConjugation P x) = _
  rw [hc]
  change (starRingEnd ℂ) (Energy.Domains.freeForm P (energyConjugation P w) x +
    Interaction.form g P (energyConjugation P w) x) = _
  rw [ht,fockConjugation_inner_flip]

theorem fiberHamiltonian_graph_reflection (g : ℝ) (P : Fock.Momentum) (u f : Fock.Space)
    (h : (u,f) ∈ (hamiltonian g P).graph) :
    (Energy.Domains.reflection u,Energy.Domains.reflection f) ∈ (hamiltonian g (-P)).graph := by
  obtain ⟨x,hx,hw⟩ := (Hamiltonian.graph_iff g P u f).mp h
  apply (Hamiltonian.graph_iff g (-P) _ _).mpr
  refine ⟨energyReflection P x,by rw [energyReflection_intertwines,hx],?_⟩
  intro w
  have hc := fiberTotalForm_reflection g P ((energyReflection P).symm w) x
  rw [LinearIsometryEquiv.apply_symm_apply] at hc
  have ht := hw ((energyReflection P).symm w)
  rw [energyReflection_symm_intertwines] at ht
  change (Hamiltonian.form g (-P) none).form w (energyReflection P x) = _
  rw [hc]
  change Energy.Domains.freeForm P ((energyReflection P).symm w) x +
    Interaction.form g P ((energyReflection P).symm w) x = _
  rw [ht,fockReflection_inner_flip]

theorem fiberHamiltonian_domain_conjugation (g : ℝ) (P : Fock.Momentum) (u : Fock.Space)
    (hu : u ∈ (hamiltonian g P).domain) : Energy.Domains.conjugation u ∈ (hamiltonian g P).domain :=
  (hamiltonian g P).mem_domain_of_mem_graph
    (fiberHamiltonian_graph_conjugation g P u _ ((hamiltonian g P).mem_graph ⟨u,hu⟩))

theorem fiberHamiltonian_domain_reflection (g : ℝ) (P : Fock.Momentum) (u : Fock.Space)
    (hu : u ∈ (hamiltonian g P).domain) : Energy.Domains.reflection u ∈ (hamiltonian g (-P)).domain :=
  (hamiltonian g (-P)).mem_domain_of_mem_graph
    (fiberHamiltonian_graph_reflection g P u _ ((hamiltonian g P).mem_graph ⟨u,hu⟩))

end WeakCoupling.Symmetry
