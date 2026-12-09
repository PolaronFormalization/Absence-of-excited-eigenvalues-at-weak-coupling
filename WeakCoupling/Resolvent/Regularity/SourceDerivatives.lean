module

public import WeakCoupling.Resolvent.Regularity.SourceSmoothC3
public import WeakCoupling.Analysis.WeightCalculus.MultiIndexExpansion

/-!
# Mixed derivatives of the singular source

The one-particle source derivatives assemble into mixed derivatives of the normalized Riesz source. Their Hilbert norms are uniformly bounded by constants times the coupling magnitude.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

local instance sourceDerivativesHighNormedGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceDerivativesHighRealSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceDerivativesHighBoundedSMul : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceDerivativesHighContinuousSMul : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

def sourceJetChartHigh (is : List (Fin 3)) (g e : ℝ) (q : Fin 3 → ℝ) (he : e ≤ 0) :
    Hamiltonian.HighSectorSpace 1 := sourceJetHigh is g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he

theorem sourceJetChartHigh_hasDerivAt_update (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (q : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => sourceJetChartHigh is g e (Function.update q i t) he)
      (sourceJetChartHigh (i::is) g e q he) (q i) := by
  let L := oneParticleHighInclusion.restrictScalars ℝ
  have hidentity (js : List (Fin 3)) (p : Fin 3 → ℝ) :
      L (sourceJetChartL2 js g e p he) = sourceJetChartHigh js g e p he :=
    sourceJetHigh_inclusion js g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he
  have hd := L.hasFDerivAt.comp_hasDerivAt (q i)
    (sourceJetChartL2_hasDerivAt_update is g e he q i)
  have hdc := hd.congr_deriv (hidentity (i::is) q)
  apply hdc.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun t => (hidentity is (Function.update q i t)).symm)

private theorem sourceCoordinateUnitBlocks {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : List (Fin 3) → (Fin 3 → ℝ) → V)
    (h : ∀ is p i, HasDerivAt (fun t : ℝ => J is (Function.update p i t)) (J (i::is) p) (p i))
    (is : List (Fin 3)) : Analysis.Calculus.coordinateBlocksPartial (is.map (fun i => (i,1))) (J []) = J is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,Analysis.Calculus.coordinateBlocksPartial]
    rw [ih]
    change Analysis.Calculus.coordinatePartial i (J is) = J (i::is)
    funext p
    exact (h is p i).deriv

theorem sourceJetL2_multiPartial (alpha : Fin 3 → ℕ) (g e : ℝ) (he : e ≤ 0)
    (q : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha (fun p => sourceJetChartL2 [] g e p he) q =
      sourceJetChartL2 (Analysis.WeightCalculus.multiIndexCoordinates alpha) g e q he := by
  rw [Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks]
  have h := sourceCoordinateUnitBlocks (fun is p => sourceJetChartL2 is g e p he)
    (fun is p i => sourceJetChartL2_hasDerivAt_update is g e he p i)
    (Analysis.WeightCalculus.multiIndexCoordinates alpha)
  exact congrFun h q

theorem normalizedSource_multiPartial (alpha : Fin 3 → ℕ) (g e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (q : Fin 3 → ℝ) :
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun p => normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q =
      sourceJetChartHigh (Analysis.WeightCalculus.multiIndexCoordinates alpha) g e q he.2 := by
  have heq : (fun p : Fin 3 → ℝ => normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) =
      (fun p => sourceJetChartHigh [] g e p he.2) := by
    funext p
    exact normalizedSource_eq_sourceJetHigh g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he
  rw [heq,Analysis.WeightCalculus.coordinateMultiPartial_eq_unitBlocks]
  have h := sourceCoordinateUnitBlocks (fun is p => sourceJetChartHigh is g e p he.2)
    (fun is p i => sourceJetChartHigh_hasDerivAt_update is g e he.2 p i)
    (Analysis.WeightCalculus.multiIndexCoordinates alpha)
  exact congrFun h q

theorem normalizedSource_derivatives_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (alpha : Fin 3 → ℕ), (∑ i, alpha i) ≤ 3 → ∀ (g e : ℝ)
      (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (q : Fin 3 → ℝ),
      ‖Analysis.Calculus.coordinateMultiPartial alpha
        (fun p => normalizedSource g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm p) he.2) q‖ ≤
        Analysis.WeightCalculus.scalarDerivativeCoefficientBound (∑ i, alpha i)*C*|g| := by
  obtain ⟨C,hC,hbound⟩ := sourceJets_uniform_bound
  refine ⟨C,hC,?_⟩
  intro alpha _ g e he q
  rw [normalizedSource_multiPartial alpha g e he q]
  have h := hbound (Analysis.WeightCalculus.multiIndexCoordinates alpha) g e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2
  simpa only [sourceJetChartHigh,sourceJetHigh_norm,
    Analysis.WeightCalculus.multiIndexCoordinates_length] using! h

end WeakCoupling.Resolvent.Regularity
