module

public import WeakCoupling.Hamiltonian.Basic

/-!
# Uniqueness

A self-adjoint operator satisfying the complete weak equation equals the signed Fröhlich
fiber Hamiltonian.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

theorem unique (g : ℝ) (P : Fock.Momentum)
    (L : Fock.Space →ₗ.[ℂ] Fock.Space) (hL : IsSelfAdjoint L)
    (hform : ∀ x : L.domain, ∃ u : EnergySpace P, Energy.embedding P u = (x : Fock.Space) ∧
      ∀ w, Energy.Domains.freeForm P w u + Interaction.form g P w u = ⟪Energy.embedding P w,L x⟫_ℂ) :
    L = hamiltonian g P := by
  rw [← form_associatedOperator]
  exact (form g P none).associatedOperator_eq_of_form_identity L hL hform

end WeakCoupling.Hamiltonian
