module

public import WeakCoupling.Resolvent.Regularity.ResolventDerivatives
public import WeakCoupling.Resolvent.Regularity.InverseDerivativeBounds

/-!
# Bounds for differentiated resolvents

The finite Leibniz expansion of the resolvent yields uniformly bounded middle factors. Each term combines relative weight derivatives with a derivative of the normalized inverse.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance resolventBoundsHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance resolventBoundsEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance resolventBoundsEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace

private theorem norm_sum_nsmul_bound {I A : Type*} [NormedAddCommGroup A]
    (s : Finset I) (c : I → ℕ) (f : I → A) (v : I → ℝ)
    (hv : ∀ i ∈ s, ‖f i‖ ≤ v i) :
    ‖∑ i ∈ s, c i • f i‖ ≤ ∑ i ∈ s, (c i : ℝ)*v i := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hN : ‖c i • f i‖ ≤ (c i : ℝ)*‖f i‖ := norm_nsmul_le
  exact hN.trans (mul_le_mul_of_nonneg_left (hv i hi) (Nat.cast_nonneg _))

theorem resolventMiddleJet_uniform :
    ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (e : ℝ) (p : Fock.Momentum) (_hn : n ≤ 2)
        (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
        (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2),
        ‖resolventMiddleJet alpha n e p he g hg hsmall‖ ≤ C := by
  classical
  have hEach (gamma : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (g : ℝ) (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
        (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        (∑ i, gamma i) ≤ 3 →
        ‖Analysis.Calculus.coordinateMultiPartial gamma
          (fun t => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hsmall) q‖ ≤ C := by
    by_cases hgamma : (∑ i, gamma i) ≤ 3
    · obtain ⟨C,hC,hbound⟩ := normalizedInverse_derivatives_uniform gamma hgamma
      exact ⟨C,hC,fun g n e hn he hg hs q _ => hbound g n e hn he hg hs q⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ h => False.elim (hgamma h)⟩
  choose C hC hBound using hEach
  intro alpha ha
  let V := fun beta gamma : Fin 3 → ℕ =>
    Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i)*C gamma*
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, (alpha i-beta i-gamma i))
  let S : ℝ := ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
    ∑ gamma ∈ Analysis.Calculus.multiIndexBox (fun i => alpha i-beta i),
      (Analysis.Calculus.multiIndexBinomial (fun i => alpha i-beta i) gamma : ℝ)*V beta gamma
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro beta _
    apply mul_nonneg (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro gamma _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _) (hC gamma).le)
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _))
  refine ⟨S+1,by positivity,?_⟩
  intro n e p hn he g hg hs
  have hNorm : ‖resolventMiddleJet alpha n e p he g hg hs‖ ≤ S := by
    dsimp only [resolventMiddleJet,S]
    apply norm_sum_nsmul_bound
    intro beta hbeta
    apply norm_sum_nsmul_bound
    intro gamma hgamma
    have hga : gamma ∈ Analysis.Calculus.multiIndexBox alpha := (Analysis.Calculus.mem_multiIndexBox alpha gamma).mpr (fun i =>
      ((Analysis.Calculus.mem_multiIndexBox _ gamma).mp hgamma i).trans (Nat.sub_le (alpha i) (beta i)))
    have hdeg : (∑ i, gamma i) ≤ 3 := (Analysis.Calculus.multiIndex_order_le alpha gamma hga).trans ha
    let A := Analysis.Calculus.coordinateMultiPartial gamma
      (fun t => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs)
      ((EuclideanSpace.equiv (Fin 3) ℝ) p)
    have hA : ‖A‖ ≤ C gamma := hBound gamma g n e hn he hg hs _ hdeg
    have hM := resolventMiddleTerm_norm_le (Analysis.WeightCalculus.multiIndexCoordinates beta)
      (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i-gamma i)) n e p he.2 A
    have hProd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (∑ i, beta i)))
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative (∑ i, (alpha i-beta i-gamma i)))
    refine hM.trans ?_
    simpa only [Analysis.WeightCalculus.multiIndexCoordinates_length,V] using! hProd
  exact hNorm.trans (le_add_of_nonneg_right zero_le_one)

end WeakCoupling.Resolvent.Regularity
