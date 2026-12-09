module

public import WeakCoupling.Resolvent.Weights.AuxiliarySymbols
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Differentiating auxiliary-weight symbols

The explicit reciprocal-weight derivative symbols satisfy coordinate derivative identities, smoothness, and uniform coordinate Lipschitz bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Weights

theorem evalScalarDerivativeTerms_contDiff {d : ℕ} (is : List (Fin d))
    (b : ℝ) (hb : 1 ≤ b) (k : ℕ) :
    ContDiff ℝ k (Analysis.WeightCalculus.evalScalarTerms (Analysis.WeightCalculus.scalarDerivativeTerms is) b) := by
  have h := Analysis.Calculus.coordinateBlocksPartial_contDiffOn (is.map (fun i => (i,1))) k
    (Analysis.WeightCalculus.scalarInverseRootWeight b) Set.univ isOpen_univ
    (Analysis.WeightCalculus.scalarInverseRootWeight_contDiff b hb (k+Analysis.Calculus.coordinateBlocksOrder (is.map (fun i => (i,1))) : ℕ)).contDiffOn
  rw [Analysis.WeightCalculus.scalarDerivativeTerms_expansion is b hb] at h
  exact contDiffOn_univ.mp h

theorem evalScalarTerms_hasDerivAt_translate {d : ℕ} (ts : List (Analysis.WeightCalculus.ScalarWeightTermData d))
    (b : ℝ) (hb : 1 ≤ b) (a p : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ => Analysis.WeightCalculus.evalScalarTerms ts b (a+Function.update p i t))
      (Analysis.WeightCalculus.evalScalarTerms (Analysis.WeightCalculus.deriveScalarTerms i ts) b (a+p)) (p i) := by
  have hv : ∀ t : ℝ, a+Function.update p i t = Function.update (a+p) i (a i+t) := by
    intro t
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Pi.add_apply,Function.update_self]
    · simp only [Pi.add_apply,Function.update_of_ne hji]
  have hl : HasDerivAt (fun t : ℝ => a i+t) 1 (p i) := by
    simpa only [id_eq] using (hasDerivAt_id (p i)).const_add (a i)
  have hd := (Analysis.WeightCalculus.evalScalarTerms_hasDerivAt_update ts b hb (a+p) i).comp (p i) hl
  convert hd using 1
  · funext t
    change Analysis.WeightCalculus.evalScalarTerms ts b (a+Function.update p i t) =
      Analysis.WeightCalculus.evalScalarTerms ts b (Function.update (a+p) i (a i+t))
    exact congrArg (Analysis.WeightCalculus.evalScalarTerms ts b) (hv t)
  · ring

def auxiliaryInverseWeightJetChart (is : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fin 3 → ℝ) (m : ℕ) (K : Fock.Configuration m) : ℝ :=
  auxiliaryInverseWeightJet is n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) m K

theorem auxiliaryInverseWeightJetChart_hasDerivAt_update
    (is : List (Fin 3)) (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p : Fin 3 → ℝ) (K : Fock.Configuration m) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => auxiliaryInverseWeightJetChart is n e (Function.update p i t) m K)
      (auxiliaryInverseWeightJetChart (i::is) n e p m K) (p i) := by
  by_cases hnm : n ≤ m
  · have hb := auxiliaryScalarParameter_ge_one n m e he hnm
    simp only [auxiliaryInverseWeightJetChart,auxiliaryInverseWeightJet,ite_eq_left hnm]
    exact evalScalarTerms_hasDerivAt_translate (Analysis.WeightCalculus.scalarDerivativeTerms is) _ hb
      (fun j => (Fock.sectorMomentum m K) j) p i
  · simpa only [auxiliaryInverseWeightJetChart,auxiliaryInverseWeightJet,ite_eq_right hnm,
      ite_eq_right (List.cons_ne_nil i is)] using
      hasDerivAt_const (p i) (if is = [] then (1 : ℝ) else 0)

theorem auxiliaryInverseWeightJetChart_contDiff (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (he : e ≤ 0) (K : Fock.Configuration m) (k : ℕ) :
    ContDiff ℝ k (fun p : Fin 3 → ℝ => auxiliaryInverseWeightJetChart is n e p m K) := by
  by_cases hnm : n ≤ m
  · have hb := auxiliaryScalarParameter_ge_one n m e he hnm
    simp only [auxiliaryInverseWeightJetChart,auxiliaryInverseWeightJet,ite_eq_left hnm]
    exact (evalScalarDerivativeTerms_contDiff is _ hb k).comp (contDiff_const.add contDiff_id)
  · simpa only [auxiliaryInverseWeightJetChart,auxiliaryInverseWeightJet,ite_eq_right hnm] using
      (contDiff_const : ContDiff ℝ k (fun _ : Fin 3 → ℝ => if is = [] then (1 : ℝ) else 0))

theorem auxiliaryInverseWeightJetChart_coordinate_lipschitz
    (is : List (Fin 3)) (n m : ℕ) (e : ℝ) (he : e ≤ 0)
    (p : Fin 3 → ℝ) (K : Fock.Configuration m) (i : Fin 3) (s t : ℝ) :
    |auxiliaryInverseWeightJetChart is n e (Function.update p i t) m K -
      auxiliaryInverseWeightJetChart is n e (Function.update p i s) m K| ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1) * |t-s| := by
  have hd (u : ℝ) : HasDerivAt
      (fun v : ℝ => auxiliaryInverseWeightJetChart is n e (Function.update p i v) m K)
      (auxiliaryInverseWeightJetChart (i::is) n e (Function.update p i u) m K) u := by
    simpa only [Function.update_self,Function.update_idem] using
      auxiliaryInverseWeightJetChart_hasDerivAt_update is n m e he (Function.update p i u) K i
  have hb (u : ℝ) : ‖auxiliaryInverseWeightJetChart (i::is) n e (Function.update p i u) m K‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (is.length+1) := by
    simpa only [auxiliaryInverseWeightJetChart,Real.norm_eq_abs,List.length_cons] using
      auxiliaryInverseWeightJet_bound (i::is) n m e ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (Function.update p i u)) he K
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u (_ : u ∈ (Set.univ : Set ℝ)) => (hd u).hasDerivWithinAt)
    (fun u (_ : u ∈ (Set.univ : Set ℝ)) => hb u)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ s) (Set.mem_univ t)
  simpa only [Real.norm_eq_abs] using h

end WeakCoupling.Resolvent.Weights
