module

public import WeakCoupling.Kernel.Regularity.AffineInputBounds
public import WeakCoupling.Kernel.Regularity.BilinearBounds

/-!
# Derivative bounds for J

The bilinear formula for J combines the uniform source and resolvent bounds into estimates for all required mixed momentum derivatives.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance jFockReal : NormedSpace ℝ Fock.Space := NormedSpace.restrictScalars ℝ ℂ _
local instance jFockModule : Module ℝ Fock.Space := jFockReal.toModule
local instance jFockBounded : IsBoundedSMul ℝ Fock.Space := NormedSpace.toIsBoundedSMul
local instance jEndGroup : NormedAddCommGroup (Fock.Space →L[ℂ] Fock.Space) := ContinuousLinearMap.toNormedAddCommGroup
local instance jEndReal : NormedSpace ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Fock.Space)).toNormedSpace
local instance jEndBounded : IsBoundedSMul ℝ (Fock.Space →L[ℂ] Fock.Space) := NormedSpace.toIsBoundedSMul

private theorem vacuum_sub_bound {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (F : D → Fock.Space) (hF : ContDiff ℝ 3 F) (A : ℝ)
    (hB : ∀ k ≤ 3,∀ x,‖iteratedFDeriv ℝ k F x‖ ≤ A)
    (k : ℕ) (hk : k ≤ 3) (x : D) :
    ‖iteratedFDeriv ℝ k (fun y => Fock.vacuum-F y) x‖ ≤ 1+A := by
  have hc : ‖iteratedFDeriv ℝ k (fun _ : D => Fock.vacuum) x‖ ≤ 1 := by
    cases k with
    | zero => simp only [norm_iteratedFDeriv_zero,Fock.vacuum_norm,le_refl]
    | succ k => simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; norm_num
  have he := iteratedFDeriv_sub_apply (contDiffAt_const : ContDiffAt ℝ k (fun _ : D => Fock.vacuum) x)
    (hF.of_le (by exact_mod_cast hk)).contDiffAt
  have hn : ‖iteratedFDeriv ℝ k (fun y => Fock.vacuum-F y) x‖ ≤
      ‖iteratedFDeriv ℝ k (fun _ : D => Fock.vacuum) x‖+‖iteratedFDeriv ℝ k F x‖ := by
    change ‖iteratedFDeriv ℝ k ((fun _ : D => Fock.vacuum)-F) x‖ ≤ _
    rw [he]
    exact norm_sub_le _ _
  exact hn.trans (add_le_add hc (hB k hk x))

theorem j_iterated_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3) (x : Fin 9 → ℝ),
      ‖iteratedFDeriv ℝ k (jCoordinates e he g hg hs) x‖ ≤ C := by
  obtain ⟨A,hA,hAB⟩ := groundSource_affine_common (inputCoordinates 1)
  obtain ⟨B,hB,hBB⟩ := groundSource_affine_common (inputCoordinates 2)
  obtain ⟨Z,hZ,hZB⟩ := extendedResolvent_affine_common sumCoordinates
  obtain ⟨X,hX,hXB⟩ := extendedResolvent_affine_common negativeCoordinates
  let E : (Fock.Space →L[ℂ] Fock.Space) →L[ℝ] Fock.Space →L[ℝ] Fock.Space := by
    simpa only [] using! operatorEvaluation_bilinear.toContinuousLinearMap
  let I : Fock.Space →L[ℝ] Fock.Space →L[ℝ] ℂ := by
    simpa only [] using! complexInner
  let CZ := ‖E‖*8*Z*(1+B)
  let CX := ‖E‖*8*X*B
  let C1 := ‖I‖*8*(1+A)*CZ
  let C2 := ‖I‖*8*A*CX
  have hCZ : 0 ≤ CZ := by dsimp [CZ]; positivity
  have hCX : 0 ≤ CX := by dsimp [CX]; positivity
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨C1+C2+1,by positivity,?_⟩
  intro e he g hg hs k hk x
  let Hq := fun y : Fin 9 → ℝ => Resolvent.Auxiliary.groundSourceVector e (coordinateBlock 1 y) he g hg hs
  let Hr := fun y : Fin 9 → ℝ => Resolvent.Auxiliary.groundSourceVector e (coordinateBlock 2 y) he g hg hs
  let Uq := fun y : Fin 9 → ℝ => Fock.vacuum-Hq y
  let Ur := fun y : Fin 9 → ℝ => Fock.vacuum-Hr y
  let RZ := fun y : Fin 9 → ℝ => Resolvent.Auxiliary.extendedResolvent 0 e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm (sumCoordinates y)) he g hg hs
  let RX := fun y : Fin 9 → ℝ => Resolvent.Auxiliary.extendedResolvent 2 e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm (negativeCoordinates y)) he g hg hs
  have hHq : ContDiff ℝ 3 Hq := (Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs).comp (coordinateBlock 1).contDiff
  have hHr : ContDiff ℝ 3 Hr := (Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs).comp (coordinateBlock 2).contDiff
  have hUq : ContDiff ℝ 3 Uq := contDiff_const.sub hHq
  have hUr : ContDiff ℝ 3 Ur := contDiff_const.sub hHr
  have hRZ : ContDiff ℝ 3 RZ := by
    simpa only [RZ,Function.comp_def] using!
      (auxiliaryExtendedResolvent_contDiff 0 e (by norm_num) he g hg hs).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp sumCoordinates.contDiff)
  have hRX : ContDiff ℝ 3 RX := by
    simpa only [RX,Function.comp_def] using!
      (auxiliaryExtendedResolvent_contDiff 2 e (by norm_num) he g hg hs).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp negativeCoordinates.contDiff)
  have hQ (i : ℕ) (hi : i ≤ 3) (y : Fin 9 → ℝ) : ‖iteratedFDeriv ℝ i Hq y‖ ≤ A := by
    have h := hAB g e he hg hs i hi y
    have ht : A*|g| ≤ A := by nlinarith
    have hN : ‖iteratedFDeriv ℝ i Hq y‖ ≤ A*|g| := by
      simpa only [Hq,coordinateBlock_eq] using! h
    exact hN.trans ht
  have hR (i : ℕ) (hi : i ≤ 3) (y : Fin 9 → ℝ) : ‖iteratedFDeriv ℝ i Hr y‖ ≤ B := by
    have h := hBB g e he hg hs i hi y
    have ht : B*|g| ≤ B := by nlinarith
    have hN : ‖iteratedFDeriv ℝ i Hr y‖ ≤ B*|g| := by
      simpa only [Hr,coordinateBlock_eq] using! h
    exact hN.trans ht
  have hUQ := vacuum_sub_bound Hq hHq A hQ
  have hUR := vacuum_sub_bound Hr hHr B hR
  have hZE := (E.contDiff.comp hRZ).clm_apply hUr
  have hXE := (E.contDiff.comp hRX).clm_apply hHr
  have hZEb (i : ℕ) (hi : i ≤ 3) (y : Fin 9 → ℝ) :
      ‖iteratedFDeriv ℝ i (fun z => E (RZ z) (Ur z)) y‖ ≤ CZ :=
    bilinear_iteratedFDeriv_bound E RZ Ur hRZ hUr Z (1+B) hZ.le (by positivity)
      (fun j hj z => hZB 0 e (by norm_num) he g hg hs j hj z) hUR i hi y
  have hXEb (i : ℕ) (hi : i ≤ 3) (y : Fin 9 → ℝ) :
      ‖iteratedFDeriv ℝ i (fun z => E (RX z) (Hr z)) y‖ ≤ CX :=
    bilinear_iteratedFDeriv_bound E RX Hr hRX hHr X B hX.le hB.le
      (fun j hj z => hXB 2 e (by norm_num) he g hg hs j hj z) hR i hi y
  have h1 := bilinear_iteratedFDeriv_bound I Uq (fun y => E (RZ y) (Ur y)) hUq hZE
    (1+A) CZ (by positivity) hCZ hUQ hZEb k hk x
  have h2 := bilinear_iteratedFDeriv_bound I Hq (fun y => E (RX y) (Hr y)) hHq hXE
    A CX hA.le hCX hQ hXEb k hk x
  have hf : jCoordinates e he g hg hs =
      (fun y => I (Uq y) (E (RZ y) (Ur y)))+(fun y => I (Hq y) (E (RX y) (Hr y))) := by
    funext y
    simp only [jCoordinates,Kernel.Construction.thresholdKernelJ,Pi.add_apply,I,E,
      IsBoundedBilinearMap.toContinuousLinearMap_apply,
      RZ,RX,Uq,Ur,Hq,Hr,sumCoordinates_physical,negativeCoordinates_physical,Resolvent.Auxiliary.z,Resolvent.Auxiliary.x]
    rfl
  have hOne : ContDiff ℝ k (fun y => I (Uq y) (E (RZ y) (Ur y))) := by
    simpa only [Function.comp_def] using!
      (((I.contDiff.comp hUq).clm_apply hZE).of_le (by exact_mod_cast hk))
  have hTwo : ContDiff ℝ k (fun y => I (Hq y) (E (RX y) (Hr y))) := by
    simpa only [Function.comp_def] using!
      (((I.contDiff.comp hHq).clm_apply hXE).of_le (by exact_mod_cast hk))
  have hAdd := iteratedFDeriv_add_apply (x := x) hOne.contDiffAt hTwo.contDiffAt
  rw [hf,hAdd]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_add_of_nonneg_right zero_le_one))

end WeakCoupling.Kernel.Regularity
