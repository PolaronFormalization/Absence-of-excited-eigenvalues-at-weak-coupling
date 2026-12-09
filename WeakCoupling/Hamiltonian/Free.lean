module

public import WeakCoupling.Hamiltonian.Uniqueness
public import WeakCoupling.Interaction.Zero

/-!
# Free

Zero coupling identifies the complete Hamiltonian with the maximal free multiplication
operator, not just their core actions.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
namespace WeakCoupling.Hamiltonian

theorem zero_coupling (P : Fock.Momentum) : hamiltonian 0 P = Energy.freeOperator P := by
  apply Eq.symm
  apply unique 0 P (Energy.freeOperator P) (Energy.Domains.freeOperator_isSelfAdjoint P)
  intro x
  obtain ⟨u,hu,hweak⟩ := (Energy.Domains.freeOperator_graph_weak_iff P _ _).mp ((Energy.freeOperator P).mem_graph x)
  refine ⟨u,hu,?_⟩
  intro w
  simpa only [Interaction.form_zero_coupling,zero_apply,add_zero] using hweak w

end WeakCoupling.Hamiltonian
