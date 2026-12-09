module

public import WeakCoupling.Resolvent.Regularity.InverseSmooth
public import WeakCoupling.Resolvent.Regularity.InteractionMultiIndex
public import WeakCoupling.Analysis.Calculus.MultiIndexOrder
public import WeakCoupling.Analysis.Calculus.MultiIndexInverse

/-!
# The inverse derivative recurrence

Differentiating the product of the normalized operator and its inverse gives an exact recurrence for every nonzero multi-index. Taking norms bounds it by lower-order inverse derivatives and interaction derivative constants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance inverseBoundsRecurrenceHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance inverseBoundsRecurrenceEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance inverseBoundsRecurrenceEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance inverseBoundsRecurrenceEndBounded (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance inverseBoundsRecurrenceEndContinuous (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem normalizedOperator_nonzero_multiPartial_norm_le (beta : Fin 3 → ℕ) (hb : beta ≠ 0)
    (g : ℝ) (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (hg : |g| ≤ 1) (q : Fin 3 → ℝ) :
    ‖Analysis.Calculus.coordinateMultiPartial beta
      (fun p => Resolvent.Auxiliary.normalizedOperator g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q‖ ≤
      interactionDerivativeBound beta*|g| := by
  let T := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.interactionOperator g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2
  let M := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedOperator g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2
  have hfun : Analysis.Calculus.coordinateMultiPartial beta M = Analysis.Calculus.coordinateMultiPartial beta T := by
    change Analysis.Calculus.coordinateMultiPartial beta (fun p => (1 : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)+T p) = _
    exact Analysis.Calculus.coordinateMultiPartial_const_add beta hb 1 T
  have hnorm : ‖Analysis.Calculus.coordinateMultiPartial beta M q‖ = ‖Analysis.Calculus.coordinateMultiPartial beta T q‖ := by
    exact congrArg (fun A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => ‖A‖) (congrFun hfun q)
  calc
    _ = ‖Analysis.Calculus.coordinateMultiPartial beta T q‖ := by simpa only [M] using! hnorm
    _ ≤ _ := interactionOperator_multiPartial_norm_le beta g n e hn he hg q

theorem normalizedInverse_multiPartial_recurrence (alpha : Fin 3 → ℕ)
    (ha : (∑ i, alpha i) ≤ 3) (ha0 : alpha ≠ 0) (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall) q =
      -Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2 hg hsmall *
        ∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0, Analysis.Calculus.multiIndexBinomial alpha beta •
          (Analysis.Calculus.coordinateMultiPartial beta
            (fun p => Resolvent.Auxiliary.normalizedOperator g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q *
           Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i)
            (fun p => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall) q) := by
  let M := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedOperator g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2
  let Q := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedInverse g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall
  have hM : ContDiff ℝ 3 M := by
    simpa only [M,Function.comp_def] using!
      (normalizedOperator_contDiff g n e hn he).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hMa : ContDiffOn ℝ (∑ i, alpha i : ℕ) M Set.univ :=
    (hM.of_le (by exact_mod_cast ha)).contDiffOn
  exact Analysis.Calculus.inverseFamily_coordinateMultiPartial M Q alpha ha0 Set.univ isOpen_univ hMa
    (fun p _ => ⟨Resolvent.Auxiliary.normalizedInverse_right g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall,
      Resolvent.Auxiliary.normalizedInverse_left g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall⟩) q (Set.mem_univ q)

theorem normalizedInverse_recurrence_norm_le (alpha : Fin 3 → ℕ)
    (ha : (∑ i, alpha i) ≤ 3) (ha0 : alpha ≠ 0) (g : ℝ) (n : ℕ) (e : ℝ)
    (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ) :
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall) q‖ ≤
      2*∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
        (interactionDerivativeBound beta*‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i)
          (fun p => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall) q‖) := by
  classical
  let M := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedOperator g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2
  let Q := fun p : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedInverse g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall
  let S := ∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0, Analysis.Calculus.multiIndexBinomial alpha beta •
    (Analysis.Calculus.coordinateMultiPartial beta M q*Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q)
  have hre := normalizedInverse_multiPartial_recurrence alpha ha ha0 g n e hn he hg hsmall q
  have hnorm : ‖Analysis.Calculus.coordinateMultiPartial alpha Q q‖ = ‖-(Q q)*S‖ := by
    simpa only [Q,M,S] using! congrArg (fun A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => ‖A‖) hre
  have hsum : ‖S‖ ≤ ∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
      (interactionDerivativeBound beta*‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q‖) := by
    calc
      _ ≤ ∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0, ‖Analysis.Calculus.multiIndexBinomial alpha beta •
          (Analysis.Calculus.coordinateMultiPartial beta M q*Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro beta hb
        have hMbeta : ‖Analysis.Calculus.coordinateMultiPartial beta M q‖ ≤ interactionDerivativeBound beta := by
          have h := normalizedOperator_nonzero_multiPartial_norm_le beta (Finset.mem_erase.mp hb).1
            g n e hn he hg q
          exact h.trans ((mul_le_mul_of_nonneg_left hg (interactionDerivativeBound_nonneg beta)).trans_eq (mul_one _))
        have hprod : ‖Analysis.Calculus.coordinateMultiPartial beta M q*Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q‖ ≤
            interactionDerivativeBound beta*‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q‖ :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right hMbeta (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q).opNorm_nonneg)
        have hN : ‖Analysis.Calculus.multiIndexBinomial alpha beta •
            (Analysis.Calculus.coordinateMultiPartial beta M q*Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q)‖ ≤
            (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
              ‖Analysis.Calculus.coordinateMultiPartial beta M q*Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) Q q‖ := norm_nsmul_le
        exact hN.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _))
  calc
    _ = ‖-(Q q)*S‖ := by simpa only [Q] using! hnorm
    _ ≤ ‖-(Q q)‖*‖S‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖Q q‖*‖S‖ := by rw [ContinuousLinearMap.opNorm_neg]
    _ ≤ 2*‖S‖ := mul_le_mul_of_nonneg_right
      (Resolvent.Auxiliary.normalizedInverse_norm_le g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2 hg hsmall) S.opNorm_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

end WeakCoupling.Resolvent.Regularity
