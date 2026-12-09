module

public import WeakCoupling.Resolvent.Regularity.SourceDerivativesComposition
public import WeakCoupling.Resolvent.Regularity.SourceDerivatives
public import WeakCoupling.Resolvent.Regularity.InverseDerivativeBounds
public import WeakCoupling.Analysis.Calculus.BlockProduct

/-!
# Bounds for the normalized source solution

The multi-index product rule combines inverse and source derivative bounds. Each derivative of the normalized source solution is bounded uniformly by a constant times the coupling magnitude.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance sourceCompBoundsHighGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceCompBoundsHighReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceCompBoundsHighModule : Module ℝ (Hamiltonian.HighSectorSpace 1) :=
  sourceCompBoundsHighReal.toModule
local instance sourceCompBoundsHighBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompBoundsHighContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul
local instance sourceCompBoundsEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceCompBoundsEndReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace 1)).toNormedSpace
local instance sourceCompBoundsEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompBoundsEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

local instance sourceCompBoundsRealEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceCompBoundsHighSelfScalarComm : SMulCommClass ℝ ℝ (Hamiltonian.HighSectorSpace 1) where
  smul_comm r s x := by
    apply Subtype.ext
    change (r : ℂ) • ((s : ℂ) • (x : Fock.Space)) =
      (s : ℂ) • ((r : ℂ) • (x : Fock.Space))
    rw [smul_smul, smul_smul, mul_comm]
local instance sourceCompBoundsRealEndSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (E := Hamiltonian.HighSectorSpace 1) (F := Hamiltonian.HighSectorSpace 1) (σ₁₂ := RingHom.id ℝ)
local instance sourceCompBoundsRealEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompBoundsRealEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

private theorem sourceCompNorm_sum_bound {I A : Type*} [NormedAddCommGroup A]
    (s : Finset I) (c : I → ℕ) (f : I → A) (v : I → ℝ) (hv : ∀ i ∈ s, ‖f i‖ ≤ v i) :
    ‖∑ i ∈ s, c i • f i‖ ≤ ∑ i ∈ s, (c i : ℝ)*v i := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hN : ‖c i • f i‖ ≤ (c i : ℝ)*‖f i‖ := norm_nsmul_le
  exact hN.trans (mul_le_mul_of_nonneg_left (hv i hi) (Nat.cast_nonneg _))

theorem normalizedInverse_source_derivatives_uniform :
    ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∃ C : ℝ, 0 < C ∧
      ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
        (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun t => Resolvent.Auxiliary.normalizedInverse g 1 e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs
            (normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2)) q‖ ≤ C*|g| := by
  classical
  obtain ⟨Cz,hCz,hzbound⟩ := sourceJets_uniform_bound
  have hEach (beta : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
        (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        (∑ i, beta i) ≤ 3 → ‖Analysis.Calculus.coordinateMultiPartial beta
          (fun t => Resolvent.Auxiliary.normalizedInverse g 1 e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs) q‖ ≤ C := by
    by_cases hb : (∑ i, beta i) ≤ 3
    · obtain ⟨C,hC,hB⟩ := normalizedInverse_derivatives_uniform beta hb
      exact ⟨C,hC,fun g e he hg hs q _ => hB g 1 e (by norm_num) he hg hs q⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ h => False.elim (hb h)⟩
  choose CQ hCQ hQB using hEach
  intro alpha ha
  let S : ℝ := ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
    (CQ beta*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, (alpha i-beta i))*Cz)
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro beta _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (hCQ beta).le (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)) hCz.le)
  refine ⟨S+1,by positivity,?_⟩
  intro g e he hg hs q
  let Q := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedInverse g 1 e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs
  let z := fun t : Fin 3 → ℝ => normalizedSource g e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2
  let B : (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) →L[ℝ] (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Hamiltonian.HighSectorSpace 1) (Hamiltonian.HighSectorSpace 1) ℝ ℝ).toContinuousLinearMap
  have hQ : ContDiff ℝ 3 Q := by
    simpa only [Q,Function.comp_def] using!
      (normalizedInverse_contDiff g 1 e (by norm_num) he hg hs).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hz : ContDiff ℝ 3 z := by
    simpa only [z,Function.comp_def] using!
      (normalizedSource_contDiff g e he).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hprod := Analysis.Calculus.coordinateMultiPartial_realBilinear alpha B Q z Set.univ isOpen_univ
    (hQ.of_le (by exact_mod_cast ha)).contDiffOn (hz.of_le (by exact_mod_cast ha)).contDiffOn q (Set.mem_univ q)
  have hNorm : ‖Analysis.Calculus.coordinateMultiPartial alpha (fun t => Q t (z t)) q‖ =
      ‖∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
        B (Analysis.Calculus.coordinateMultiPartial beta Q q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) z q)‖ := by
    simpa only [B] using! congrArg (fun u : Hamiltonian.HighSectorSpace 1 => ‖u‖) hprod
  have hZ (delta : Fin 3 → ℕ) : ‖Analysis.Calculus.coordinateMultiPartial delta z q‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, delta i)*Cz*|g| := by
    have hd := normalizedSource_multiPartial delta g e he q
    have hj := hzbound (Analysis.WeightCalculus.multiIndexCoordinates delta) g e
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2
    calc
      _ = ‖sourceJetChartHigh (Analysis.WeightCalculus.multiIndexCoordinates delta) g e q he.2‖ := by
        simpa only [z] using! congrArg (fun u : Hamiltonian.HighSectorSpace 1 => ‖u‖) hd
      _ ≤ _ := by
        simpa only [sourceJetChartHigh,sourceJetHigh_norm,
          Analysis.WeightCalculus.multiIndexCoordinates_length] using! hj
  have hsum : ‖∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
      B (Analysis.Calculus.coordinateMultiPartial beta Q q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) z q)‖ ≤
      ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
        (CQ beta*(Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, (alpha i-beta i))*Cz*|g|)) := by
    apply sourceCompNorm_sum_bound
    intro beta hb
    have hdeg := (Analysis.Calculus.multiIndex_order_le alpha beta hb).trans ha
    have hQB' : ‖Analysis.Calculus.coordinateMultiPartial beta Q q‖ ≤ CQ beta := hQB beta g e he hg hs q hdeg
    have happly : ‖B (Analysis.Calculus.coordinateMultiPartial beta Q q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) z q)‖ ≤
        ‖Analysis.Calculus.coordinateMultiPartial beta Q q‖*‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) z q‖ := by
      change ‖Analysis.Calculus.coordinateMultiPartial beta Q q (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) z q)‖ ≤ _
      exact (Analysis.Calculus.coordinateMultiPartial beta Q q).le_opNorm _
    exact happly.trans (mul_le_mul hQB' (hZ _) (norm_nonneg _) (hCQ beta).le)
  calc
    _ = _ := by simpa only [Q,z] using! hNorm
    _ ≤ _ := hsum
    _ = S*|g| := by simp only [S,Finset.sum_mul,mul_assoc]
    _ ≤ (S+1)*|g| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg g)

end WeakCoupling.Resolvent.Regularity
