module

public import WeakCoupling.Resolvent.Regularity.InverseSmooth
public import WeakCoupling.Resolvent.Regularity.ResolventFactorTerms
public import WeakCoupling.Resolvent.Weights.OperatorMultiIndex
public import WeakCoupling.Analysis.Calculus.BlockProduct

/-!
# Factoring resolvent derivatives

Every mixed derivative of the physical resolvent factors as G B G, where G is the inverse free weight and B is a finite sum of bounded operator products.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance resolventDerivativesHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance resolventDerivativesEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance resolventDerivativesEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance resolventDerivativesEndBounded (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance resolventDerivativesEndContinuous (n : ℕ) : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  IsBoundedSMul.continuousSMul

theorem resolventMiddleTerm_norm_le (is js : List (Fin 3)) (n : ℕ) (e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) (A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :
    ‖resolventMiddleTerm is js n e p he A‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length * ‖A‖ * Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length := by
  let D := relativeWeightJet is n e p he
  let E := relativeWeightJet js n e p he
  have hD : ‖D‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length := relativeWeightJet_norm_le is n e p he
  have hE : ‖E.adjoint‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length :=
    (ContinuousLinearMap.adjoint.norm_map E).trans_le (relativeWeightJet_norm_le js n e p he)
  change ‖D.comp (A.comp E.adjoint)‖ ≤ _
  calc
    _ ≤ ‖D‖*‖A.comp E.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖D‖*(‖A‖*‖E.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) D.opNorm_nonneg
    _ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(‖A‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound js.length) :=
      mul_le_mul hD (mul_le_mul_of_nonneg_left hE A.opNorm_nonneg)
        (mul_nonneg A.opNorm_nonneg E.adjoint.opNorm_nonneg)
        (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
    _ = _ := by ring

def resolventMiddleJet (alpha : Fin 3 → ℕ) (n : ℕ) (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n :=
  ∑ beta ∈ Analysis.Calculus.multiIndexBox alpha, Analysis.Calculus.multiIndexBinomial alpha beta •
    ∑ gamma ∈ Analysis.Calculus.multiIndexBox (fun i => alpha i-beta i),
      Analysis.Calculus.multiIndexBinomial (fun i => alpha i-beta i) gamma •
        resolventMiddleTerm (Analysis.WeightCalculus.multiIndexCoordinates beta)
          (Analysis.WeightCalculus.multiIndexCoordinates (fun i => alpha i-beta i-gamma i)) n e p he.2
          (Analysis.Calculus.coordinateMultiPartial gamma
            (fun q => Resolvent.Auxiliary.normalizedInverse g n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2 hg hsmall)
            ((EuclideanSpace.equiv (Fin 3) ℝ) p))

theorem resolvent_multiPartial_factor (alpha : Fin 3 → ℕ) (ha : (∑ i, alpha i) ≤ 3)
    (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (q : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun t => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hsmall) q =
      (Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2).comp
        ((resolventMiddleJet alpha n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he g hg hsmall).comp
          (Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2)) := by
  let G := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.physicalFreeInverse n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2
  let Q := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.normalizedInverse g n e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he.2 hg hsmall
  let B := ContinuousLinearMap.mul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)
  let H := fun t => B (Q t) (G t)
  have hG : ContDiff ℝ 3 G := by
    simpa only [G,Function.comp_def] using!
      (Resolvent.Weights.auxiliaryPhysicalFreeInverse_contDiff n e he.2).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hQ : ContDiff ℝ 3 Q := by
    simpa only [Q,Function.comp_def] using!
      (normalizedInverse_contDiff g n e hn he hg hsmall).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hH : ContDiff ℝ 3 H := by
    simpa only [H,Function.comp_apply] using! (B.contDiff.comp hQ).clm_apply hG
  have hGa : ContDiffOn ℝ (∑ i, alpha i : ℕ) G Set.univ :=
    (hG.of_le (by exact_mod_cast ha)).contDiffOn
  have hHa : ContDiffOn ℝ (∑ i, alpha i : ℕ) H Set.univ :=
    (hH.of_le (by exact_mod_cast ha)).contDiffOn
  have ho := Analysis.Calculus.coordinateMultiPartial_realBilinear alpha B G H Set.univ isOpen_univ hGa hHa q (Set.mem_univ q)
  have hi (beta : Fin 3 → ℕ) :
      Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i) H q =
        ∑ gamma ∈ Analysis.Calculus.multiIndexBox (fun i => alpha i-beta i),
          Analysis.Calculus.multiIndexBinomial (fun i => alpha i-beta i) gamma •
            B (Analysis.Calculus.coordinateMultiPartial gamma Q q)
              (Analysis.Calculus.coordinateMultiPartial (fun i => alpha i-beta i-gamma i) G q) := by
    have hd : (∑ i, (alpha i-beta i)) ≤ 3 :=
      (Finset.sum_le_sum (fun i _ => Nat.sub_le (alpha i) (beta i))).trans ha
    exact Analysis.Calculus.coordinateMultiPartial_realBilinear (fun i => alpha i-beta i) B Q G Set.univ isOpen_univ
      (hQ.of_le (by exact_mod_cast hd)).contDiffOn (hG.of_le (by exact_mod_cast hd)).contDiffOn q (Set.mem_univ q)
  change Analysis.Calculus.coordinateMultiPartial alpha (fun t => B (G t) (H t)) q = _
  rw [ho]
  let L := ContinuousLinearMap.mulLeftRight ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) (G q) (G q)
  have hL (A : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :
      L A = (G q).comp (A.comp (G q)) := by
    simp only [L,ContinuousLinearMap.mulLeftRight_apply,mul_assoc]
    apply ContinuousLinearMap.ext
    intro u
    rfl
  rw [←hL]
  change _ = L (resolventMiddleJet alpha n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he g hg hsmall)
  simp only [resolventMiddleJet,ContinuousLinearEquiv.apply_symm_apply,map_sum,map_nsmul]
  apply Finset.sum_congr rfl
  intro beta _
  apply congrArg (fun A => Analysis.Calculus.multiIndexBinomial alpha beta • A)
  rw [hi beta]
  simp only [map_sum,map_nsmul]
  apply Finset.sum_congr rfl
  intro gamma _
  apply congrArg (fun A => Analysis.Calculus.multiIndexBinomial (fun i => alpha i-beta i) gamma • A)
  dsimp only [G]
  rw [Resolvent.Weights.auxiliaryPhysicalFreeInverse_multiPartial,Resolvent.Weights.auxiliaryPhysicalFreeInverse_multiPartial]
  rw [hL]
  exact resolventMiddleTerm_factor _ _ n e _ he.2 _

end WeakCoupling.Resolvent.Regularity
