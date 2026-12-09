module

public import WeakCoupling.Analysis.Calculus.CoordinateWords
public import WeakCoupling.Analysis.FiniteDifferences.VariableDifferences

/-!
# Local coordinate derivative identities

On an open set, ordered coordinate derivatives agree with evaluations of the iterated Fréchet derivative. The identity gives a local bound for each multi-index partial derivative.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Analysis.Calculus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ordered derivative identification is local on an arbitrary open set.
It does not require a global smooth extension of the function. -/
theorem coordinateWordPartial_eq_iteratedFDeriv_on (is : List (Fin d)) (F : (Fin d → ℝ) → V)
    (S : Set (Fin d → ℝ)) (hS : IsOpen S)
    (hF : ContDiffOn ℝ (is.length : ℕ) F S) (q : Fin d → ℝ) (hq : q ∈ S) :
    coordinateWordPartial is F q =
      iteratedFDeriv ℝ is.length F q
        (Analysis.FiniteDifferences.listDirections (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)) is) := by
  induction is generalizing q with
  | nil => rfl
  | cons i is ih =>
    have ht : ContDiffOn ℝ (is.length : ℕ) F S := hF.of_le (by simp)
    have he : Set.EqOn (coordinateWordPartial is F)
        (fun p => iteratedFDeriv ℝ is.length F p
          (Analysis.FiniteDifferences.listDirections (fun j : Fin d => (Pi.single j 1 : Fin d → ℝ)) is)) S :=
      fun p hp => ih ht p hp
    have heq := coordinateIterate_congr_of_isOpen i 1 _ _ S hS he hq
    change coordinatePartial i (coordinateWordPartial is F) q = coordinatePartial i
      (fun p => iteratedFDeriv ℝ is.length F p
        (Analysis.FiniteDifferences.listDirections (fun j : Fin d => (Pi.single j 1 : Fin d → ℝ)) is)) q at heq
    have hAt : ContDiffAt ℝ ((i::is).length : ℕ) F q := (hF q hq).contDiffAt (hS.mem_nhds hq)
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ is.length F) q :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show is.length < (i::is).length by simp))
    have ha := hd.hasFDerivAt.continuousMultilinear_apply_const
      (Analysis.FiniteDifferences.listDirections (fun j : Fin d => (Pi.single j 1 : Fin d → ℝ)) is)
    rw [coordinateWordPartial,heq,coordinatePartial_eq_fderiv i _ q ha.differentiableAt]
    exact (hd.iteratedFDeriv_succ_apply_left'
      (m := Analysis.FiniteDifferences.listDirections (fun j : Fin d => (Pi.single j 1 : Fin d → ℝ)) (i::is))).symm

/-- The reverse norm bridge uses only ordinary C^k regularity at the point,
so it also applies at boundary momenta via the prescribed larger open set. -/
theorem coordinateMultiPartial_norm_le_iterated_at (alpha : Fin d → ℕ)
    (F : (Fin d → ℝ) → V) (q : Fin d → ℝ)
    (hF : ContDiffAt ℝ (∑ i, alpha i : ℕ) F q) :
    ‖coordinateMultiPartial alpha F q‖ ≤ ‖iteratedFDeriv ℝ (∑ i, alpha i : ℕ) F q‖ := by
  classical
  have hWithin : ContDiffWithinAt ℝ (∑ i, alpha i : ℕ) F Set.univ q := hF.contDiffWithinAt
  have hfinite : ((∑ i,alpha i : ℕ) : WithTop ENat) ≠ ((⊤ : ENat) : WithTop ENat) := by
    exact_mod_cast ENat.natCast_ne_top (∑ i,alpha i)
  obtain ⟨S,hS,hq,hOn⟩ := hWithin.contDiffOn' (m := (∑ i, alpha i : ℕ)) le_rfl
    (fun h => False.elim (hfinite h))
  simp only [Set.insert_eq_of_mem (Set.mem_univ q),Set.univ_inter] at hOn
  rw [Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks,←coordinateWordPartial_unitBlocks,
    coordinateWordPartial_eq_iteratedFDeriv_on _ F S hS
      (by simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length] using hOn) q hq]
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