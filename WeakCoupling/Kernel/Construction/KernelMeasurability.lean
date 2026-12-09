module

public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.PullThrough.Operator.InverseContinuity
public import WeakCoupling.Cutoff.Inverse.SourceTransport
public import WeakCoupling.Resolvent.Regularity.SourceDerivativesComposition

/-!
# Measurability and continuity of the kernels

Continuous resolvent and source families give joint continuity of J. The denominator estimates give continuity of C on the allowed momentum ball and joint measurability of both singular and cutoff kernels.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

private theorem extend_continuous (n : ℕ)
    (R : Fock.Momentum → Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) (hR : Continuous R) :
    Continuous (fun p : Fock.Momentum => (Hamiltonian.HighSectorSpace n).subtypeL.comp ((R p).comp (Hamiltonian.highSectorProject n))) :=
  (hR.clm_comp_const (Hamiltonian.highSectorProject n)).const_clm_comp (Hamiltonian.HighSectorSpace n).subtypeL

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem cutoffThresholdSourceVector_continuous (Lambda : Analysis.PositiveCutoff) :
    Continuous (cutoffThresholdSourceVector e he g hg hs Lambda) := by
  let J : Hamiltonian.HighEnergySpace (-(0 : Fock.Momentum)) 1 →L[ℂ] Fock.Space :=
    (Energy.embedding (-(0 : Fock.Momentum))).comp (Hamiltonian.HighEnergySpace (-(0 : Fock.Momentum)) 1).subtypeL
  let z := Analysis.Forms.loadRiesz (Cutoff.Inverse.sourceLoad g (-(0 : Fock.Momentum)) 1 Lambda.val)
  let Q := fun p : Fock.Momentum => Cutoff.Inverse.referenceInverse 1 e 0 p (by norm_num) he g hg hs Lambda
  have hQ : Continuous Q := PullThrough.Operator.cutoffCommonEnergyInverse_continuous 1 e 0 (by norm_num) he g hg hs Lambda
  have h : Continuous (fun p : Fock.Momentum => J (Q p z)) :=
    J.continuous.comp (hQ.clm_apply continuous_const)
  have heq (p : Fock.Momentum) : J (Q p z) = cutoffThresholdSourceVector e he g hg hs Lambda p := by
    have hsol : Q p z = Cutoff.Inverse.referenceSourceSolution 1 e 0 p (by norm_num) he g hg hs Lambda := by
      unfold Cutoff.Inverse.referenceSourceSolution
      rw [Cutoff.Inverse.referenceSourceLoad_eq]
    rw [hsol,Cutoff.Inverse.referenceGroundSource_eq]
    change Energy.embedding (-(0 : Fock.Momentum))
      (Energy.coordinateChange (-(0 : Fock.Momentum)) (-p)
        (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))) = _
    exact Energy.coordinateChange_intertwines (-(0 : Fock.Momentum)) (-p) _
  have hfun : (fun p : Fock.Momentum => J (Q p z)) = cutoffThresholdSourceVector e he g hg hs Lambda := funext heq
  rw [←hfun]
  exact h

private theorem j_continuous
    (h : Fock.Momentum → Fock.Space)
    (Z X : Fock.Momentum → Fock.Space →L[ℂ] Fock.Space)
    (hh : Continuous h) (hZ : Continuous Z) (hX : Continuous X) :
    Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      ⟪Fock.vacuum-h t.2.1,Z (t.1+t.2.1+t.2.2) (Fock.vacuum-h t.2.2)⟫_ℂ +
      ⟪h t.2.1,X t.1 (h t.2.2)⟫_ℂ) := by
  have hq : Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => h t.2.1) :=
    hh.comp (continuous_fst.comp continuous_snd)
  have hr : Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => h t.2.2) :=
    hh.comp (continuous_snd.comp continuous_snd)
  have hz : Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Z (t.1+t.2.1+t.2.2)) :=
    hZ.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd))
  have hx : Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => X t.1) := hX.comp continuous_fst
  exact ((continuous_const.sub hq).inner (𝕜 := ℂ) (hz.clm_apply (continuous_const.sub hr))).add
    (hq.inner (𝕜 := ℂ) (hx.clm_apply hr))

theorem thresholdKernelJ_continuous :
    Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => thresholdKernelJ e he g hg hs t.1 t.2.1 t.2.2) := by
  have hh : Continuous (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hs) :=
    (Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs).continuous
  have hz : Continuous (fun p : Fock.Momentum => Resolvent.Auxiliary.z e p he g hg hs) :=
    extend_continuous 0 _ (Resolvent.Regularity.resolvent_contDiff g 0 e (by norm_num) he hg hs).continuous
  have hx0 : Continuous (fun p : Fock.Momentum => Resolvent.Auxiliary.extendedResolvent 2 e p he g hg hs) :=
    extend_continuous 2 _ (Resolvent.Regularity.resolvent_contDiff g 2 e (by norm_num) he hg hs).continuous
  have hx : Continuous (fun P : Fock.Momentum => Resolvent.Auxiliary.x e he g hg hs P) := hx0.comp continuous_neg
  exact j_continuous (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
    (fun p : Fock.Momentum => Resolvent.Auxiliary.z e p he g hg hs)
    (fun P : Fock.Momentum => Resolvent.Auxiliary.x e he g hg hs P) hh hz hx

theorem cutoffThresholdKernelJ_continuous (Lambda : Analysis.PositiveCutoff) :
    Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => cutoffThresholdKernelJ e he g hg hs Lambda t.1 t.2.1 t.2.2) := by
  have hz : Continuous (fun p : Fock.Momentum => Cutoff.Inverse.z e p he Lambda g hg hs) :=
    extend_continuous 0 _ (PullThrough.Operator.cutoffAuxiliaryResolvent_continuous 0 e (by norm_num) he g hg hs Lambda)
  have hx0 : Continuous (fun p : Fock.Momentum => Cutoff.Inverse.extendedResolvent 2 e p he Lambda g hg hs) :=
    extend_continuous 2 _ (PullThrough.Operator.cutoffAuxiliaryResolvent_continuous 2 e (by norm_num) he g hg hs Lambda)
  have hx : Continuous (fun P : Fock.Momentum => Cutoff.Inverse.x e he Lambda g hg hs P) := hx0.comp continuous_neg
  exact j_continuous (cutoffThresholdSourceVector e he g hg hs Lambda)
    (fun p : Fock.Momentum => Cutoff.Inverse.z e p he Lambda g hg hs)
    (fun P : Fock.Momentum => Cutoff.Inverse.x e he Lambda g hg hs P)
    (cutoffThresholdSourceVector_continuous e he g hg hs Lambda) hz hx

private theorem denominator_continuous (e : ℝ) :
    Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => 1+e-‖t.1‖^2) :=
  continuous_const.sub (continuous_fst.norm.pow 2)

theorem thresholdKernelC_measurable :
    Measurable (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => thresholdKernelC e he g hg hs t.1 t.2.1 t.2.2) := by
  have hi := Complex.continuous_ofReal.measurable.comp (denominator_continuous e).measurable.inv
  exact hi.sub (thresholdKernelJ_continuous e he g hg hs).measurable

theorem cutoffThresholdKernelC_measurable (Lambda : Analysis.PositiveCutoff) :
    Measurable (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => cutoffThresholdKernelC e he g hg hs Lambda t.1 t.2.1 t.2.2) := by
  have hi := Complex.continuous_ofReal.measurable.comp (denominator_continuous e).measurable.inv
  exact hi.sub (cutoffThresholdKernelJ_continuous e he g hg hs Lambda).measurable

theorem thresholdKernelC_continuousOn :
    ContinuousOn (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => thresholdKernelC e he g hg hs t.1 t.2.1 t.2.2)
      {t | ‖t.1‖ ≤ 1/4} := by
  intro t ht
  have hn : 1+e-‖t.1‖^2 ≠ 0 := ne_of_gt
    ((by norm_num : (0:ℝ)<11/16).trans_le (thresholdKernel_denominator_lower e he t.1 ht))
  have hi : ContinuousAt (fun x : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      (((1+e-‖x.1‖^2)⁻¹ : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp ((denominator_continuous e).continuousAt.inv₀ hn)
  exact (hi.sub (thresholdKernelJ_continuous e he g hg hs).continuousAt).continuousWithinAt

theorem cutoffThresholdKernelC_continuousOn (Lambda : Analysis.PositiveCutoff) :
    ContinuousOn (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => cutoffThresholdKernelC e he g hg hs Lambda t.1 t.2.1 t.2.2)
      {t | ‖t.1‖ ≤ 1/4} := by
  intro t ht
  have hn : 1+e-‖t.1‖^2 ≠ 0 := ne_of_gt
    ((by norm_num : (0:ℝ)<11/16).trans_le (thresholdKernel_denominator_lower e he t.1 ht))
  have hi : ContinuousAt (fun x : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      (((1+e-‖x.1‖^2)⁻¹ : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp ((denominator_continuous e).continuousAt.inv₀ hn)
  exact (hi.sub (cutoffThresholdKernelJ_continuous e he g hg hs Lambda).continuousAt).continuousWithinAt

end WeakCoupling.Kernel.Construction
