module

public import WeakCoupling.Resolvent.Regularity.SourceDerivatives
public import WeakCoupling.Analysis.Calculus.TotalDerivative

/-!
# The total derivative of the normalized source

The coordinate source derivatives assemble into the Fréchet derivative on three-dimensional momentum space. Its operator norm is bounded uniformly in momentum and reference energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

local instance sourceDerivativesFrechetHighNormedGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceDerivativesFrechetHighRealSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceDerivativesFrechetHighBoundedSMul : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceDerivativesFrechetHighContinuousSMul : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

local instance sourceDerivativesFrechetTotalDerivativeNorm :
    Norm (Fock.Momentum →L[ℝ] Hamiltonian.HighSectorSpace 1) := ContinuousLinearMap.hasOpNorm

theorem sourceJetHigh_hasFDerivAt (is : List (Fin 3)) (g e : ℝ) (he : e ≤ 0) (p : Fock.Momentum) :
    HasFDerivAt (fun q : Fock.Momentum => sourceJetHigh is g e q he)
      (Analysis.Calculus.euclideanCoordinateDerivative 3 (fun i => sourceJetHigh (i::is) g e p he)) p := by
  apply Analysis.Calculus.euclideanContinuousPartials_hasFDerivAt 3 _
    (fun q i => sourceJetHigh (i::is) g e q he) Set.univ isOpen_univ
  · intro i
    exact (sourceJetHigh_contDiff (i::is) g e he 0).continuous.continuousOn
  · intro q _ i
    have h := sourceJetChartHigh_hasDerivAt_update is g e he
      ((EuclideanSpace.equiv (Fin 3) ℝ) q) i
    simpa only [sourceJetChartHigh,ContinuousLinearEquiv.symm_apply_apply] using! h
  · exact Set.mem_univ p

theorem normalizedSource_hasFDerivAt (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (p : Fock.Momentum) :
    HasFDerivAt (fun q : Fock.Momentum => normalizedSource g e q he.2)
      (Analysis.Calculus.euclideanCoordinateDerivative 3 (fun i => sourceJetHigh [i] g e p he.2)) p := by
  have heq : (fun q : Fock.Momentum => normalizedSource g e q he.2) =
      (fun q => sourceJetHigh [] g e q he.2) := by
    funext q
    exact normalizedSource_eq_sourceJetHigh g e q he
  rw [heq]
  exact sourceJetHigh_hasFDerivAt [] g e he.2 p

theorem normalizedSource_fderiv_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (p : Fock.Momentum),
      ‖fderiv ℝ (fun q : Fock.Momentum => normalizedSource g e q he.2) p‖ ≤ C*|g| := by
  obtain ⟨Cv,hCv,hv⟩ := sourceJets_uniform_bound
  let A := Analysis.Calculus.coordinateDerivativeAssembler (E := Hamiltonian.HighSectorSpace 1) 3
  let L := (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  let C := ‖A‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound 1*Cv*‖L‖
  have hA : 0 ≤ ‖A‖ := A.opNorm_nonneg
  have hL : 0 ≤ ‖L‖ := L.opNorm_nonneg
  have hCr := Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative 1
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg hA hCr) hCv.le) hL
  refine ⟨C+1,by positivity,?_⟩
  intro g e he p
  have hd := (normalizedSource_hasFDerivAt g e he p).fderiv
  have hnorm : ‖fderiv ℝ (fun q : Fock.Momentum => normalizedSource g e q he.2) p‖ =
      ‖Analysis.Calculus.euclideanCoordinateDerivative 3 (fun i => sourceJetHigh [i] g e p he.2)‖ := by
    simpa only [] using! congrArg (fun T : Fock.Momentum →L[ℝ] Hamiltonian.HighSectorSpace 1 => ‖T‖) hd
  have htuple : ‖(fun i : Fin 3 => sourceJetHigh [i] g e p he.2)‖ ≤
      Analysis.WeightCalculus.scalarDerivativeCoefficientBound 1*Cv*|g| := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCr hCv.le) (abs_nonneg g))).mpr
    intro i
    simpa only [sourceJetHigh_norm,List.length_singleton] using! hv [i] g e p he.2
  have hcoord : ‖Analysis.Calculus.coordinateDerivative 3 (fun i => sourceJetHigh [i] g e p he.2)‖ ≤
      ‖A‖*(Analysis.WeightCalculus.scalarDerivativeCoefficientBound 1*Cv*|g|) :=
    (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left htuple hA)
  calc
    _ = ‖Analysis.Calculus.euclideanCoordinateDerivative 3 (fun i => sourceJetHigh [i] g e p he.2)‖ := hnorm
    _ ≤ ‖Analysis.Calculus.coordinateDerivative 3 (fun i => sourceJetHigh [i] g e p he.2)‖*‖L‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖A‖*(Analysis.WeightCalculus.scalarDerivativeCoefficientBound 1*Cv*|g|))*‖L‖ :=
      mul_le_mul_of_nonneg_right hcoord hL
    _ = C*|g| := by dsimp only [C]; ring
    _ ≤ (C+1)*|g| := by nlinarith [abs_nonneg g]

end WeakCoupling.Resolvent.Regularity
