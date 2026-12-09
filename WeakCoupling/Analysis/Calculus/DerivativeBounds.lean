module

public import WeakCoupling.Analysis.Calculus.CoordinateWords
public import WeakCoupling.Analysis.Calculus.MultilinearBounds
public import WeakCoupling.Analysis.FiniteDifferences.VariableDifferences
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

/-!
# Derivative bounds from multi-indices

Bounds for ordered multi-index partial derivatives control the full iterated Fréchet derivative. The comparison constant depends only on the dimension and derivative order.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Analysis.Calculus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem multiIndexCoordinates_count (alpha : Fin d → ℕ) (i : Fin d) :
    (Analysis.WeightCalculus.multiIndexCoordinates alpha).count i = alpha i := by
  classical
  simp [Analysis.WeightCalculus.multiIndexCoordinates,Analysis.WeightCalculus.coordinateBlockIndices,List.count_flatMap,
    List.map_ofFn,List.sum_ofFn,List.count_replicate]

theorem coordinateWordPartial_multiIndex (is : List (Fin d)) :
    is.Perm (Analysis.WeightCalculus.multiIndexCoordinates (fun i => is.count i)) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [multiIndexCoordinates_count]

theorem coordinateMultiPartial_word (alpha : Fin d → ℕ) (F : (Fin d → ℝ) → V) :
    coordinateMultiPartial alpha F = coordinateWordPartial (Analysis.WeightCalculus.multiIndexCoordinates alpha) F := by
  rw [Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks,coordinateWordPartial_unitBlocks]

theorem coordinateWordPartial_eq_iteratedFDeriv_ofFn {k : ℕ} (is : Fin k → Fin d)
    (F : (Fin d → ℝ) → V) (hF : ContDiff ℝ k F) (q : Fin d → ℝ) :
    coordinateWordPartial (List.ofFn is) F q =
      iteratedFDeriv ℝ k F q (fun j => Pi.single (is j) 1) := by
  have hn := coordinateWordPartial_eq_iteratedFDeriv (List.ofFn is) F
    (by simpa only [List.length_ofFn] using hF) q
  have hdir : Analysis.FiniteDifferences.listDirections (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) (List.ofFn is) =
      (fun j => (Pi.single (is (Fin.cast (by simp) j)) 1 : Fin d → ℝ)) := by
    funext j
    rw [Analysis.FiniteDifferences.listDirections_eq_get,List.get_ofFn]
  rw [hdir] at hn
  have hc (n : ℕ) (h : n = k) :
      iteratedFDeriv ℝ n F q (fun j => Pi.single (is (Fin.cast h j)) 1) =
        iteratedFDeriv ℝ k F q (fun j => Pi.single (is j) 1) := by
    subst n
    rfl
  exact hn.trans (hc _ List.length_ofFn)

/-- Canonical partial bounds control the complete derivative, with
the dimension-only factor d^k. Finite real Schwarz is proved in the tools
module; no analyticity or unprovided derivative estimates are assumed. -/
theorem iteratedFDeriv_norm_le_multiIndex (k : ℕ) (F : (Fin d → ℝ) → V)
    (hF : ContDiff ℝ k F) (K : ℝ) (hK : 0 ≤ K) (q : Fin d → ℝ)
    (hbound : ∀ alpha : Fin d → ℕ, (∑ i, alpha i) = k →
      ‖coordinateMultiPartial alpha F q‖ ≤ K) :
    ‖iteratedFDeriv ℝ k F q‖ ≤ (d : ℝ)^k*K := by
  apply multilinearMap_norm_le_coordinates d k _ K hK
  intro is
  rw [←coordinateWordPartial_eq_iteratedFDeriv_ofFn is F hF q]
  let alpha : Fin d → ℕ := fun i => (List.ofFn is).count i
  have hp : (List.ofFn is).Perm (Analysis.WeightCalculus.multiIndexCoordinates alpha) :=
    coordinateWordPartial_multiIndex (List.ofFn is)
  have hdegree : (∑ i, alpha i) = k :=
    (Analysis.WeightCalculus.multiIndexCoordinates_length alpha).symm.trans
      (hp.length_eq.symm.trans (List.length_ofFn (f := is)))
  have hword := coordinateWordPartial_perm hp F (by simpa only [List.length_ofFn] using hF)
  rw [hword,←coordinateMultiPartial_word]
  exact hbound alpha hdegree

theorem coordinateMultiPartial_norm_le_iterated (alpha : Fin d → ℕ)
    (F : (Fin d → ℝ) → V) (hF : ContDiff ℝ (∑ i, alpha i : ℕ) F) (q : Fin d → ℝ) :
    ‖coordinateMultiPartial alpha F q‖ ≤ ‖iteratedFDeriv ℝ (∑ i, alpha i : ℕ) F q‖ := by
  classical
  rw [coordinateMultiPartial_word,coordinateWordPartial_eq_iteratedFDeriv _ F
    (by simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length] using hF)]
  have hp : (∏ j : Fin (Analysis.WeightCalculus.multiIndexCoordinates alpha).length,
      ‖Analysis.FiniteDifferences.listDirections (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
        (Analysis.WeightCalculus.multiIndexCoordinates alpha) j‖) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [Analysis.FiniteDifferences.listDirections_eq_get,Pi.norm_single,norm_one]
  have hb := (iteratedFDeriv ℝ (Analysis.WeightCalculus.multiIndexCoordinates alpha).length F q).le_opNorm
    (Analysis.FiniteDifferences.listDirections (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) (Analysis.WeightCalculus.multiIndexCoordinates alpha))
  rw [hp,mul_one] at hb
  exact hb.trans_eq (congrArg (fun n : ℕ => ‖iteratedFDeriv ℝ n F q‖)
    (Analysis.WeightCalculus.multiIndexCoordinates_length alpha))

end WeakCoupling.Analysis.Calculus