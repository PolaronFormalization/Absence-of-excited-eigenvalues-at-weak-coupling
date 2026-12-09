module

public import WeakCoupling.Analysis.Calculus.MultiIndexBlocks
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Multi-index coefficients

The finite box of multi-indices below a given index carries the product of the coordinate binomial coefficients. These coefficients organize the multivariable Leibniz formula.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Analysis.Calculus

variable {d : ℕ}

def multiIndexBox (alpha : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (alpha i+1))

def multiIndexBinomial (alpha beta : Fin d → ℕ) : ℕ :=
  ∏ i, (alpha i).choose (beta i)

theorem mem_multiIndexBox (alpha beta : Fin d → ℕ) :
    beta ∈ multiIndexBox alpha ↔ ∀ i, beta i ≤ alpha i := by
  simp only [multiIndexBox,Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]

theorem zero_mem_multiIndexBox (alpha : Fin d → ℕ) :
    (0 : Fin d → ℕ) ∈ multiIndexBox alpha :=
  (mem_multiIndexBox alpha 0).mpr (fun _ => Nat.zero_le _)

theorem multiIndexBinomial_zero (alpha : Fin d → ℕ) :
    multiIndexBinomial alpha 0 = 1 := by
  simp [multiIndexBinomial]

theorem multiIndexBinomial_self (alpha : Fin d → ℕ) :
    multiIndexBinomial alpha alpha = 1 := by
  simp [multiIndexBinomial]

theorem coordinateBlocksOrder_ofFn (alpha : Fin d → ℕ) :
    coordinateBlocksOrder (List.ofFn (fun i : Fin d => (i,alpha i))) = ∑ i, alpha i := by
  have h : ∀ (bs : List (Fin d × ℕ)),
      coordinateBlocksOrder bs = (bs.map Prod.snd).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b bs hb => simp only [coordinateBlocksOrder,List.map_cons,List.sum_cons,hb]
  rw [h,List.map_ofFn]
  change (List.ofFn alpha).sum = ∑ i, alpha i
  exact List.sum_ofFn

theorem multiIndexBox_sum_split_zero {V : Type*} [AddCommMonoid V]
    (alpha : Fin d → ℕ) (F : (Fin d → ℕ) → V) :
    (∑ beta ∈ multiIndexBox alpha, F beta) =
      F 0 + ∑ beta ∈ (multiIndexBox alpha).erase 0, F beta := by
  classical
  exact (Finset.add_sum_erase _ F (zero_mem_multiIndexBox alpha)).symm

end WeakCoupling.Analysis.Calculus
