module

public import WeakCoupling.Resolvent.Regularity.InverseSmooth
public import WeakCoupling.Resolvent.Regularity.SourceSmoothC3
public import WeakCoupling.Resolvent.Regularity.SourceEnergy

/-!
# Smoothness of the source solution

The source solution is the product of the physical inverse weight, normalized inverse, and normalized source. Their real-norm regularity gives three continuous momentum derivatives in the full Fock Hilbert space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance sourceCompositionHighGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace 1)
local instance sourceCompositionHighReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceCompositionHighModule : Module ℝ (Hamiltonian.HighSectorSpace 1) :=
  sourceCompositionHighReal.toModule
local instance sourceCompositionFockReal : NormedSpace ℝ Fock.Space :=
  NormedSpace.restrictScalars ℝ ℂ _
local instance sourceCompositionHighBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompositionHighContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul
local instance sourceCompositionFockBounded : IsBoundedSMul ℝ Fock.Space :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompositionFockContinuous : ContinuousSMul ℝ Fock.Space :=
  IsBoundedSMul.continuousSMul
local instance sourceCompositionEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceCompositionEndReal : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace 1)).toNormedSpace
local instance sourceCompositionEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompositionEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

local instance sourceCompositionRealEndGroup : NormedAddCommGroup (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance sourceCompositionHighSelfScalarComm : SMulCommClass ℝ ℝ (Hamiltonian.HighSectorSpace 1) where
  smul_comm r s x := by
    apply Subtype.ext
    change (r : ℂ) • ((s : ℂ) • (x : Fock.Space)) =
      (s : ℂ) • ((r : ℂ) • (x : Fock.Space))
    rw [smul_smul, smul_smul, mul_comm]
local instance sourceCompositionRealEndSpace : NormedSpace ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜' := ℝ)
    (E := Hamiltonian.HighSectorSpace 1) (F := Hamiltonian.HighSectorSpace 1) (σ₁₂ := RingHom.id ℝ)
local instance sourceCompositionRealEndBounded : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  NormedSpace.toIsBoundedSMul
local instance sourceCompositionRealEndContinuous : ContinuousSMul ℝ (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
  IsBoundedSMul.continuousSMul

theorem normalizedInverse_source_contDiff (g e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall
      (normalizedSource g e p he.2)) := by
  let V : (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) →L[ℝ]
      (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Hamiltonian.HighSectorSpace 1) (Hamiltonian.HighSectorSpace 1) ℝ ℝ).toContinuousLinearMap
  have hQc : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall) := by
    simpa only [] using! normalizedInverse_contDiff g 1 e (by norm_num) he hg hsmall
  have hQ : ContDiff ℝ 3 (fun p : Fock.Momentum => V (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall)) := by
    simpa only [Function.comp_def] using! V.contDiff.comp hQc
  have hzc : ContDiff ℝ 3 (fun p : Fock.Momentum => normalizedSource g e p he.2) := by
    simpa only [] using! normalizedSource_contDiff g e he
  have h := hQ.clm_apply hzc
  change ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall
    (normalizedSource g e p he.2)) at h
  exact h

theorem groundSourceVector_contDiff (g e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hsmall) := by
  let V : (Hamiltonian.HighSectorSpace 1 →L[ℂ] Hamiltonian.HighSectorSpace 1) →L[ℝ]
      (Hamiltonian.HighSectorSpace 1 →L[ℝ] Hamiltonian.HighSectorSpace 1) :=
    (ContinuousLinearMap.restrictScalarsIsometry ℂ (Hamiltonian.HighSectorSpace 1) (Hamiltonian.HighSectorSpace 1) ℝ ℝ).toContinuousLinearMap
  have hGc : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.physicalFreeInverse 1 e p he.2) := by
    simpa only [] using! Resolvent.Weights.auxiliaryPhysicalFreeInverse_contDiff 1 e he.2
  have hG : ContDiff ℝ 3 (fun p : Fock.Momentum => V (Resolvent.Auxiliary.physicalFreeInverse 1 e p he.2)) := by
    simpa only [Function.comp_def] using! V.contDiff.comp hGc
  have hh := hG.clm_apply (normalizedInverse_source_contDiff g e he hg hsmall)
  have hfull := ((Hamiltonian.HighSectorSpace 1).subtypeL.restrictScalars ℝ).contDiff.comp hh
  have hfun : (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hsmall) =
      (fun p : Fock.Momentum => (Resolvent.Auxiliary.physicalFreeInverse 1 e p he.2
        (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (normalizedSource g e p he.2)) : Fock.Space)) := by
    funext p
    exact groundSourceVector_formula g e p he hg hsmall
  change ContDiff ℝ 3 (fun p : Fock.Momentum => (Resolvent.Auxiliary.physicalFreeInverse 1 e p he.2
    (Resolvent.Auxiliary.normalizedInverse g 1 e p he.2 hg hsmall (normalizedSource g e p he.2)) : Fock.Space)) at hfull
  rw [hfun]
  exact hfull

end WeakCoupling.Resolvent.Regularity
