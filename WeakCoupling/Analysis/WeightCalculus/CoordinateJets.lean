module

public import WeakCoupling.Analysis.Calculus.TotalDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinate Jets

Finite continuous coordinate jets give norm C^r regularity. The partial hypotheses are
derivatives; the result iterates norm calculus checked total derivative and the fderiv
characterization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Topology
namespace WeakCoupling.Analysis.WeightCalculus

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
theorem contDiffOn_of_continuousCoordinateJets
    (J : List (Fin d) → (Fin d → ℝ) → V) (r : ℕ)
    (S : Set (Fin d → ℝ)) (hS : IsOpen S)
    (hcontinuous : ∀ is, is.length ≤ r → ContinuousOn (J is) S)
    (hpartial : ∀ is, is.length < r → ∀ p ∈ S, ∀ i : Fin d,
      HasDerivAt (fun t : ℝ => J is (Function.update p i t)) (J (i::is) p) (p i)) :
    ∀ k : ℕ, ∀ is : List (Fin d), is.length+k ≤ r → ContDiffOn ℝ k (J is) S := by
  intro k
  induction k with
  | zero =>
    intro is hlen
    exact contDiffOn_zero.mpr (hcontinuous is (by omega))
  | succ k ih =>
    intro is hlen
    have hnext : ∀ i : Fin d, ContDiffOn ℝ k (J (i::is)) S := by
      intro i
      apply ih
      simp only [List.length_cons]
      omega
    have hD : ∀ i : Fin d, ContinuousOn (fun p => J (i::is) p) S :=
      fun i => (hnext i).continuousOn
    have hFD : ∀ p ∈ S, HasFDerivAt (J is)
        (Analysis.Calculus.coordinateDerivative d (fun i => J (i::is) p)) p := by
      intro p hp
      exact Analysis.Calculus.continuousCoordinatePartials_hasFDerivAt d (J is) (fun p i => J (i::is) p)
        S hS hD (hpartial is (by omega)) p hp
    have htuple : ContDiffOn ℝ k (fun p => (fun i : Fin d => J (i::is) p)) S :=
      contDiffOn_pi.mpr hnext
    have hL : ContDiffOn ℝ k (fun p => Analysis.Calculus.coordinateDerivative d (fun i => J (i::is) p)) S :=
      (Analysis.Calculus.coordinateDerivativeAssembler (E := V) d).contDiff.comp_contDiffOn htuple
    have he : ((k+1 : ℕ) : WithTop ENat) = (k : WithTop ENat)+1 := by simp
    rw [he,contDiffOn_succ_iff_fderiv_of_isOpen hS]
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact (hFD p hp).differentiableAt.differentiableWithinAt
    · intro hk
      simp at hk
    · exact hL.congr (fun p hp => (hFD p hp).fderiv)

end WeakCoupling.Analysis.WeightCalculus
