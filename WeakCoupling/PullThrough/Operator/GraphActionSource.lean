module

public import WeakCoupling.PullThrough.Operator.GraphAction
public import WeakCoupling.PullThrough.Operator.CutoffGraph

/-!
# The graph action at a cutoff resolvent

The bounded shifted graph action agrees with the compressed maximal operator. Evaluating
it at the cutoff resolvent vector recovers the physical source.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.PullThrough.Operator

theorem cutoffShiftFreeGraphAction_high_graph (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (x : Energy.GraphSpace P)
    (hx : Energy.graphEmbedding P x ∈ Hamiltonian.HighSectorSpace n) :
    ∃ r : Hamiltonian.HighSectorSpace n,
      (r : Fock.Space) = cutoffShiftFreeGraphAction g P n Λ e x ∧
      (⟨Energy.graphEmbedding P x,hx⟩,r) ∈
        (LinearPMap.shift (Hamiltonian.compressed g P n (some Λ))
          ((e-1+(n : ℝ) : ℝ) : ℂ)).graph := by
  let q : Hamiltonian.HighSectorSpace n := ⟨Energy.graphEmbedding P x,hx⟩
  have hfree : ((q : Fock.Space),Energy.freeActionOnGraph P x) ∈ (Energy.freeOperator P).graph := by
    have h := (Energy.freeOperator P).mem_graph (freeGraphInput P x)
    rw [freeGraphInput_action] at h
    exact h
  let f : Hamiltonian.HighSectorSpace n := ⟨Energy.freeActionOnGraph P x,Cutoff.Domain.freeGraph_preserves_high P n q _ hfree⟩
  obtain ⟨y,hy,hcut⟩ := Cutoff.Domain.highFreeGraph_cutoffGraph g P n Λ q f hfree
  have hyN : Energy.numberCoordinates P (y : EnergySpace P) = Fock.Annihilation.numberCoordinates P x := by
    apply Fock.numberFormEmbedding_injective
    rw [Energy.numberCoordinates_intertwines,Fock.Annihilation.numberCoordinates_embedding]
    exact congrArg (fun u : Hamiltonian.HighSectorSpace n => (u : Fock.Space)) hy
  let b : Hamiltonian.HighSectorSpace n := Hamiltonian.highSectorProject n
    ((f : Fock.Space)+Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y)
  let c : ℂ := ((e-1+(n : ℝ) : ℝ) : ℂ)
  let r : Hamiltonian.HighSectorSpace n := b-c • q
  refine ⟨r,?_,?_⟩
  · change Fock.highSectorProjection n (Energy.freeActionOnGraph P x+
      Interaction.smearedField P (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) y) - c • Energy.graphEmbedding P x = _
    change Fock.highSectorProjection n (Energy.freeActionOnGraph P x+
      Fock.Field.fieldRestriction (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (Energy.numberCoordinates P y)) -
        c • Energy.graphEmbedding P x = _
    rw [hyN]
    rfl
  · apply (LinearPMap.shift_graph_iff _ _ _).mpr
    change (q,(b-c • q)+c • q) ∈ (Hamiltonian.compressed g P n (some Λ)).graph
    rw [sub_add_cancel]
    exact hcut

theorem cutoffShiftFreeGraphAction_resolvent (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (f : Hamiltonian.HighSectorSpace n) :
    cutoffShiftFreeGraphAction g (-p) n Λ e
      (cutoffAuxiliaryGraphCoordinate n e p hn he Λ g hg hs f) = (f : Fock.Space) := by
  let x := cutoffAuxiliaryGraphCoordinate n e p hn he Λ g hg hs f
  have hx : Energy.graphEmbedding (-p) x ∈ Hamiltonian.HighSectorSpace n := by
    rw [cutoffAuxiliaryGraphCoordinate_physical]
    exact (Cutoff.Inverse.resolvent n e p he Λ g hg hs f).property
  obtain ⟨r,hr,hgraph⟩ := cutoffShiftFreeGraphAction_high_graph g (-p) n Λ e x hx
  have hq : (⟨Energy.graphEmbedding (-p) x,hx⟩ : Hamiltonian.HighSectorSpace n) =
      Cutoff.Inverse.resolvent n e p he Λ g hg hs f := by
    apply Subtype.ext
    exact cutoffAuxiliaryGraphCoordinate_physical n e p hn he Λ g hg hs f
  rw [hq] at hgraph
  let hR := Cutoff.Inverse.resolvent_isResolvent n e p hn he Λ g hg hs
  have hF : (Cutoff.Inverse.resolvent n e p he Λ g hg hs f,f) ∈
      (LinearPMap.shift (Hamiltonian.compressed g (-p) n (some Λ))
        ((e-1+(n : ℝ) : ℝ) : ℂ)).graph := by
    exact (LinearPMap.shift _ _).mem_graph_iff.mpr
      ⟨hR.input f,rfl,hR.shift_input f⟩
  have hrf : r=f := (LinearPMap.shift _ _).mem_graph_snd_inj hgraph hF rfl
  exact hr.symm.trans (congrArg (fun u : Hamiltonian.HighSectorSpace n => (u : Fock.Space)) hrf)

end WeakCoupling.PullThrough.Operator
