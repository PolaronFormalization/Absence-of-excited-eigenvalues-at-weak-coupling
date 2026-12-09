module

public import WeakCoupling.Resolvent.Regularity.SourceDerivativesCompositionBounds
public import WeakCoupling.Resolvent.Weights.OperatorMultiIndex

/-!
# Uniform derivatives of the physical source solution

Applying the differentiated free inverse weight to the normalized source solution yields uniform full-Fock bounds for all mixed derivatives through order three.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance sourceFinalBoundsHighGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceFinalBoundsHighReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceFinalBoundsHighModule : Module ℝ (Hamiltonian.HighSectorSpace 1) :=
  sourceFinalBoundsHighReal.toModule
local instance sourceFinalBoundsFockReal : NormedSpace ℝ Fock.Space :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceFinalBoundsFockModule : Module ℝ Fock.Space :=
  sourceFinalBoundsFockReal.toModule
local instance sourceFinalBoundsHighBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceFinalBoundsHighContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul
local instance sourceFinalBoundsFockBounded : IsBoundedSMul ℝ Fock.Space :=
  NormedSpace.toIsBoundedSMul
local instance sourceFinalBoundsFockContinuous : ContinuousSMul ℝ Fock.Space :=
  IsBoundedSMul.continuousSMul
local instance sourceFinalBoundsEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceFinalBoundsEndReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace 1)).toNormedSpace
local instance sourceFinalBoundsEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceFinalBoundsEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

local instance sourceFinalBoundsRealEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceFinalBoundsHighSelfScalarComm : SMulCommClass ℝ ℝ (Hamiltonian.HighSectorSpace 1) where
  smul_comm r s x := by
    apply Subtype.ext
    change (r : ℂ) • ((s : ℂ) • (x : Fock.Space)) =
      (s : ℂ) • ((r : ℂ) • (x : Fock.Space))
    rw [smul_smul, smul_smul, mul_comm]
local instance sourceFinalBoundsRealEndSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (E := Hamiltonian.HighSectorSpace 1) (F := Hamiltonian.HighSectorSpace 1) (σ₁₂ := RingHom.id ℝ)
local instance sourceFinalBoundsRealEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceFinalBoundsRealEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

private theorem source_derivatives_norm_sum {I A : Type*} [NormedAddCommGroup A]
    (s : Finset I) (c : I → ℕ) (f : I → A) (v : I → ℝ) (hv : ∀ i ∈ s, ‖f i‖ ≤ v i) :
    ‖∑ i ∈ s, c i • f i‖ ≤ ∑ i ∈ s, (c i : ℝ)*v i := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  exact norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (hv i hi) (Nat.cast_nonneg _))

theorem groundSourceVector_derivatives_uniform :
    ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∃ C : ℝ, 0 < C ∧
      ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
        (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C*|g| := by
  classical
  have hEach (delta : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
        (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        (∑ i, delta i) ≤ 3 → ‖Analysis.Calculus.coordinateMultiPartial delta
          (fun t => Resolvent.Auxiliary.normalizedInverse g 1 e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs
            (normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2)) q‖ ≤ C*|g| := by
    by_cases hd : (∑ i, delta i) ≤ 3
    · obtain ⟨C,hC,hB⟩ := normalizedInverse_source_derivatives_uniform delta hd
      exact ⟨C,hC,fun g e he hg hs q _ => hB g e he hg hs q⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ h => False.elim (hd h)⟩
  choose CH hCH hHB using hEach
  intro alpha ha
  let S : ℝ := ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
    (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i)*CH (fun i => alpha i-beta i))
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro beta _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _) (hCH _).le)
  refine ⟨S+1,by positivity,?_⟩
  intro g e he hg hs q
  let G := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.physicalFreeInverse 1 e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2
  let H := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedInverse g 1 e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hs
      (normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2)
  let V : (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) →L[ℝ]
      (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Hamiltonian.HighSectorSpace 1) (Hamiltonian.HighSectorSpace 1) ℝ ℝ).toContinuousLinearMap
  let U : Hamiltonian.HighSectorSpace 1 →L[ℝ] Fock.Space := (Hamiltonian.HighSectorSpace 1).subtypeL.restrictScalars ℝ
  let B : (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) →L[ℝ]
      (Hamiltonian.HighSectorSpace 1 →L[ℝ] Fock.Space) :=
    ((ContinuousLinearMap.compL ℝ (Hamiltonian.HighSectorSpace 1) (Hamiltonian.HighSectorSpace 1) Fock.Space) U).comp V
  have hG : ContDiff ℝ 3 G := by
    simpa only [G,Function.comp_def] using!
      (Resolvent.Weights.auxiliaryPhysicalFreeInverse_contDiff 1 e he.2).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hH : ContDiff ℝ 3 H := by
    simpa only [H,Function.comp_def] using!
      (normalizedInverse_source_contDiff g e he hg hs).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hp := Analysis.Calculus.coordinateMultiPartial_realBilinear alpha B G H Set.univ isOpen_univ
    (hG.of_le (by exact_mod_cast ha)).contDiffOn (hH.of_le (by exact_mod_cast ha)).contDiffOn q (Set.mem_univ q)
  have hf : (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) =
      (fun t => B (G t) (H t)) := by
    funext t
    exact groundSourceVector_formula g e _ he hg hs
  have hNorm : ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ =
      ‖∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
        B (Analysis.Calculus.coordinateMultiPartial beta G q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q)‖ := by
    rw [hf]
    exact congrArg (fun u : Fock.Space => ‖u‖) hp
  have hsum : ‖∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
      B (Analysis.Calculus.coordinateMultiPartial beta G q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q)‖ ≤
      ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, (Analysis.Calculus.multiIndexBinomial alpha beta : ℝ)*
        (Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i)*(CH (fun i => alpha i-beta i)*|g|)) := by
    apply source_derivatives_norm_sum
    intro beta hb
    have hd : (∑ i, (alpha i-beta i)) ≤ 3 :=
      (Finset.sum_le_sum (fun i _ => Nat.sub_le (alpha i) (beta i))).trans ha
    have hGb : ‖Analysis.Calculus.coordinateMultiPartial beta G q‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, beta i) :=
      Resolvent.Weights.auxiliaryPhysicalFreeInverse_multiPartial_norm_le beta 1 e he.2 q
    have hHb : ‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q‖ ≤ CH (fun i => alpha i-beta i)*|g| :=
      hHB _ g e he hg hs q hd
    have hA : ‖B (Analysis.Calculus.coordinateMultiPartial beta G q) (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q)‖ ≤
        ‖Analysis.Calculus.coordinateMultiPartial beta G q‖*‖Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q‖ := by
      change ‖(Analysis.Calculus.coordinateMultiPartial beta G q (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q) : Fock.Space)‖ ≤ _
      exact (Analysis.Calculus.coordinateMultiPartial beta G q).le_opNorm _
    exact hA.trans (mul_le_mul hGb hHb (norm_nonneg _) (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _))
  calc
    _ = _ := hNorm
    _ ≤ _ := hsum
    _ = S*|g| := by simp only [S,Finset.sum_mul,mul_assoc]
    _ ≤ (S+1)*|g| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg g)

end WeakCoupling.Resolvent.Regularity
