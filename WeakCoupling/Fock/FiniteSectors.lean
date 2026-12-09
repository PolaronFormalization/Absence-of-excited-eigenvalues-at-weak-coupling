module

public import MathPhys
public import WeakCoupling.Fock.CoordinateMaps
public import Mathlib.Data.Fintype.Perm

/-!
# Density of finite-sector vectors

The ranges of the finite particle-number projections form a dense family in the Hilbert
sum. This gives the finite-sector approximation used for operator domains and field
identities.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

set_option backward.isDefEq.respectTransparency.types false in

lemma dense_finite_sectors (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
    [∀ n, NormedSpace ℂ (E n)] : Dense (⋃ m, Set.range (lp.truncation E m)) := by
  intro u
  apply mem_closure_of_tendsto (lp.truncation_tendsto E u)
  exact Filter.Eventually.of_forall (fun m => Set.mem_iUnion.mpr ⟨m,⟨u,rfl⟩⟩)

end WeakCoupling.Fock
