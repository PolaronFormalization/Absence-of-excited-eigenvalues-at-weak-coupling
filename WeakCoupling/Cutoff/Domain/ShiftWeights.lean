module

public import WeakCoupling.Cutoff.Domain.FreeWeights
public import WeakCoupling.Energy.Domains.Weights

/-!
# The shifted free weighted domain

The shifted free symbol is measurable, permutation invariant, and bounded below by one.
It defines a weighted Fock domain and satisfies the scalar estimates needed to control
the number form norm of its inverse.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.Cutoff.Domain

def freeShiftWeight (P : Fock.Momentum) (c : ℝ) (n : ℕ) (K : Fock.Configuration n) : ℝ :=
  Froehlich.Fiber.freeSymbol P n K+c

theorem freeShiftWeight_measurable (P : Fock.Momentum) (c : ℝ) (n : ℕ) :
    Measurable (freeShiftWeight P c n) := (Froehlich.Fiber.freeSymbol_measurable P n).add_const c

theorem freeShiftWeight_permutation (P : Fock.Momentum) (c : ℝ) (n : ℕ)
    (tau : Equiv.Perm (Fin n)) (K : Fock.Configuration n) :
    freeShiftWeight P c n (fun i => K (tau i))=freeShiftWeight P c n K := by
  simp only [freeShiftWeight,Froehlich.Fiber.freeSymbol_permutation]

theorem freeShiftWeight_lower (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) (n : ℕ) (K : Fock.Configuration n) :
    1 ≤ freeShiftWeight P c n K := by
  have h := Froehlich.Fiber.freeSymbol_nonneg P n K
  unfold freeShiftWeight
  linarith

theorem freeShiftWeight_number_ratio_sq (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c)
    (n : ℕ) (K : Fock.Configuration n) :
    (Real.sqrt ((n : ℝ)+1)/freeShiftWeight P c n K)^2 ≤ 1/c := by
  exact freeShift_number_sqrt_ratio_sq (‖Fock.sectorMomentum n K-P‖^2) c n (sq_nonneg _) hc

def freeShiftWeightedGraph (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c) :
    Analysis.WeightedGraph Fock.Space Fock.Space :=
  Energy.Domains.weightedGraph (freeShiftWeight P c) (freeShiftWeight_measurable P c)
    (freeShiftWeight_lower P c hc) (freeShiftWeight_permutation P c)

end WeakCoupling.Cutoff.Domain
