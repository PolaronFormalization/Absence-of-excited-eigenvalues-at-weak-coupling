module

public import MathPhys
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Tactic

/-!
# Pairing with particle-number cutoffs

Projection onto finitely many bosonic sectors is symmetric for the Fock-space inner
product. The pairing identity allows a particle-number cutoff to be moved between the
two arguments.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

section HilbertCutoffs
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

lemma cutoff_pairing (m : ℕ) (u v : lp E 2) : ⟪lp.truncation E m u,v⟫_ℂ = ⟪u,lp.truncation E m v⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [lp.truncation_apply,lp.truncation_apply]
  by_cases hn : n ≤ m <;> simp [hn]
end HilbertCutoffs

end WeakCoupling.Fock
