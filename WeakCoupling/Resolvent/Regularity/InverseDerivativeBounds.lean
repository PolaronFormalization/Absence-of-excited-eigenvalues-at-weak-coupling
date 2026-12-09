module

public import WeakCoupling.Resolvent.Regularity.InverseDerivativeBoundsRecurrence
public import WeakCoupling.Analysis.Calculus.InverseRecurrence

/-!
# Uniform bounds for inverse derivatives

The multi-index inverse recurrence yields parameter-independent bounds for the derivatives of the normalized inverse through order three.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance inverseBoundsHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance inverseBoundsEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance inverseBoundsEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance inverseBoundsEndBounded (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance inverseBoundsEndContinuous (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

private structure InverseBoundParameters where
  n : ℕ
  hn : n ≤ 2
  e : ℝ
  he : e ∈ Set.Icc (-1/4 : ℝ) 0
  g : ℝ
  hg : |g| ≤ 1
  hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2
  q : Fin 3 → ℝ

theorem normalizedInverse_derivatives_uniform :
    ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℝ) (n : ℕ) (e : ℝ) (_hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
        (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun p => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2 hg hsmall) q‖ ≤ C := by
  let F : (Fin 3 → ℕ) → InverseBoundParameters → ℝ := fun alpha P =>
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => Resolvent.Auxiliary.normalizedInverse P.g P.n P.e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p)
        P.he.2 P.hg P.hsmall) P.q‖
  have hzero : ∀ P : InverseBoundParameters, F 0 P ≤ 2 := by
    intro P
    simpa only [F,Analysis.Calculus.coordinateMultiPartial_zero] using!
      Resolvent.Auxiliary.normalizedInverse_norm_le P.g P.n P.e
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm P.q) P.he.2 P.hg P.hsmall
  have hrec : ∀ alpha, (∑ i, alpha i) ≤ 3 → alpha ≠ 0 → ∀ P : InverseBoundParameters,
      F alpha P ≤ 2*∑ beta ∈ (Analysis.Calculus.multiIndexBox alpha).erase 0,
        (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*(interactionDerivativeBound beta*F (fun i => alpha i-beta i) P) := by
    intro alpha ha ha0 P
    simpa only [F] using! normalizedInverse_recurrence_norm_le alpha ha ha0
      P.g P.n P.e P.hn P.he P.hg P.hsmall P.q
  have h := Analysis.Calculus.uniformInverseRecurrence_bound 3 F interactionDerivativeBound
    interactionDerivativeBound_nonneg hzero hrec
  intro alpha ha
  obtain ⟨C,hC,hbound⟩ := h alpha ha
  refine ⟨C,hC,?_⟩
  intro g n e hn he hg hsmall q
  let P : InverseBoundParameters := ⟨n,hn,e,he,g,hg,hsmall,q⟩
  simpa only [F,P] using! hbound P

end WeakCoupling.Resolvent.Regularity
