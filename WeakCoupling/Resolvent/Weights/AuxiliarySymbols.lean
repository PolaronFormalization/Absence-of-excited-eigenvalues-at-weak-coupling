module

public import WeakCoupling.Analysis.WeightCalculus.ScalarRegularity
public import WeakCoupling.Resolvent.Auxiliary.FreeInverse

/-!
# Symbols for derivatives of the inverse weight

Scalar derivative formulas give measurable permutation-invariant symbols for the inverse auxiliary weight. Their zeroth order is the free inverse weight, and higher orders satisfy relative pointwise bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Weights

def auxiliaryInverseWeightJet (is : List (Fin 3)) (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (m : ℕ) (K : Fock.Configuration m) : ℝ :=
  if n ≤ m then Analysis.WeightCalculus.evalScalarTerms (Analysis.WeightCalculus.scalarDerivativeTerms is) ((m : ℝ)+1-(n : ℝ)-e)
    (fun i => (Fock.sectorMomentum m K+p) i) else if is = [] then 1 else 0

theorem auxiliaryWeight_eq_scalar_root (n m : ℕ) (e : ℝ) (p : Fock.Momentum)
    (hnm : n ≤ m) (K : Fock.Configuration m) :
    Resolvent.Auxiliary.weight n e p m K = Analysis.WeightCalculus.scalarWeightRoot ((m : ℝ)+1-(n : ℝ)-e)
      (fun i => (Fock.sectorMomentum m K+p) i) := by
  rw [Resolvent.Auxiliary.weight_of_ge n m e p hnm,Analysis.WeightCalculus.scalarWeightRoot,Analysis.WeightCalculus.scalarWeightSquare_euclidean]
  simp only [Froehlich.Fiber.freeSymbol,sub_neg_eq_add]
  congr 1
  ring

theorem auxiliaryScalarParameter_ge_one (n m : ℕ) (e : ℝ) (he : e ≤ 0) (hnm : n ≤ m) :
    1 ≤ (m : ℝ)+1-(n : ℝ)-e := by
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  linarith

theorem auxiliaryInverseWeightJet_nil (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (K : Fock.Configuration m) :
    auxiliaryInverseWeightJet [] n e p m K = (Resolvent.Auxiliary.weight n e p m K)⁻¹ := by
  by_cases hnm : n ≤ m
  · have hb := auxiliaryScalarParameter_ge_one n m e he hnm
    have h := congrFun (Analysis.WeightCalculus.scalarDerivativeTerms_expansion ([] : List (Fin 3))
      ((m : ℝ)+1-(n : ℝ)-e) hb) (fun i => (Fock.sectorMomentum m K+p) i)
    change Analysis.WeightCalculus.scalarInverseRootWeight _ _ = Analysis.WeightCalculus.evalScalarTerms (Analysis.WeightCalculus.scalarDerivativeTerms []) _ _ at h
    rw [auxiliaryInverseWeightJet,ite_eq_left hnm,← h,auxiliaryWeight_eq_scalar_root n m e p hnm]
    exact one_div _
  · simp only [auxiliaryInverseWeightJet,ite_eq_right hnm,Resolvent.Auxiliary.weight,inv_one,ite_true]

theorem auxiliaryPhysicalFreeInverse_jet_ae (n m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0)
    (f : Hamiltonian.HighSectorSpace n) :
    (fun K => (auxiliaryInverseWeightJet [] n e p m K : ℂ) • Energy.physicalSector m ((f : Fock.Space) m) K)
      =ᵐ[Fock.sectorMeasure m]
      Energy.physicalSector m ((Resolvent.Auxiliary.physicalFreeInverse n e p he f : Fock.Space) m) := by
  simpa only [auxiliaryInverseWeightJet_nil n m e p he] using Resolvent.Auxiliary.physicalFreeInverse_ae n m e p he f

theorem auxiliaryInverseWeightJet_relative_bound (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) (K : Fock.Configuration m) :
    |auxiliaryInverseWeightJet is n e p m K| ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length * (Resolvent.Auxiliary.weight n e p m K)⁻¹ := by
  by_cases hnm : n ≤ m
  · have hb := auxiliaryScalarParameter_ge_one n m e he hnm
    have h := Analysis.WeightCalculus.scalarDerivativeTerms_relative_bound is ((m : ℝ)+1-(n : ℝ)-e) hb
      (fun i => (Fock.sectorMomentum m K+p) i)
    rw [Analysis.WeightCalculus.scalarDerivativeTerms_expansion is _ hb] at h
    simpa only [auxiliaryInverseWeightJet,ite_eq_left hnm,Analysis.WeightCalculus.scalarInverseRootWeight,one_div,
      auxiliaryWeight_eq_scalar_root n m e p hnm] using h
  · by_cases his : is = []
    · subst is
      simp only [auxiliaryInverseWeightJet,ite_eq_right hnm,Resolvent.Auxiliary.weight,ite_true,
        Analysis.WeightCalculus.scalarDerivativeCoefficientBound,List.length_nil,abs_one,inv_one,mul_one,le_rfl]
    · simpa only [auxiliaryInverseWeightJet,ite_eq_right hnm,ite_eq_right his,Resolvent.Auxiliary.weight,ite_eq_right hnm,abs_zero,inv_one,mul_one]
        using Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length

theorem auxiliaryInverseWeightJet_bound (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) (K : Fock.Configuration m) :
    |auxiliaryInverseWeightJet is n e p m K| ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := by
  have hr := auxiliaryInverseWeightJet_relative_bound is n m e p he K
  have hW := Resolvent.Auxiliary.weight_ge_one n m e p he K
  have hi : (Resolvent.Auxiliary.weight n e p m K)⁻¹ ≤ 1 := by
    simpa only [one_div] using (div_le_one (zero_lt_one.trans_le hW)).mpr hW
  exact hr.trans (by nlinarith [Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length])

theorem scalarWeightTerm_measurable {d : ℕ} (c : ℝ) (beta : Fin d → ℕ) (j : ℕ) (b : ℝ) :
    Measurable (Analysis.WeightCalculus.scalarWeightTerm c beta j b) := by
  unfold Analysis.WeightCalculus.scalarWeightTerm Analysis.WeightCalculus.scalarWeightRoot Analysis.WeightCalculus.scalarWeightSquare
  fun_prop

theorem evalScalarTerms_measurable {d : ℕ} (ts : List (Analysis.WeightCalculus.ScalarWeightTermData d)) (b : ℝ) :
    Measurable (Analysis.WeightCalculus.evalScalarTerms ts b) := by
  induction ts with
  | nil => exact measurable_const
  | cons t ts ih =>
    change Measurable (Analysis.WeightCalculus.scalarWeightTerm t.coefficient t.powers t.shift b + Analysis.WeightCalculus.evalScalarTerms ts b)
    exact (scalarWeightTerm_measurable t.coefficient t.powers t.shift b).add ih

theorem auxiliaryInverseWeightJet_measurable (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p : Fock.Momentum) : Measurable (auxiliaryInverseWeightJet is n e p m) := by
  unfold auxiliaryInverseWeightJet
  split_ifs with hnm
  · exact (evalScalarTerms_measurable _ _).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.measurable.comp ((Fock.sectorMomentum_measurable m).add_const p))
  · exact measurable_const
  · exact measurable_const

theorem auxiliaryInverseWeightJet_permutation (is : List (Fin 3)) (n m : ℕ)
    (e : ℝ) (p : Fock.Momentum) (tau : Equiv.Perm (Fin m)) (K : Fock.Configuration m) :
    auxiliaryInverseWeightJet is n e p m (fun i => K (tau i)) = auxiliaryInverseWeightJet is n e p m K := by
  simp only [auxiliaryInverseWeightJet,Fock.sectorMomentum_permutation]

end WeakCoupling.Resolvent.Weights
