module

public import WeakCoupling.Kernel.Construction.BoundsDiagonal
public import WeakCoupling.PullThrough.Operator.InverseContinuity
public import WeakCoupling.SelfEnergy.Smooth

/-!
# Continuity and integrability of the diagonal correction

The cutoff diagonal correction is continuous in momentum. Its uniform bound implies absolute integrability against the product of two one-particle L² functions, including translated arguments.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem cutoffThresholdDiagonal_continuous (Lambda : Analysis.PositiveCutoff) :
    Continuous (fun p : Fock.Momentum => cutoffThresholdDiagonal e he g hg hs Lambda p) := by
  let v := PullThrough.Source.cutoffOneParticleSource g Lambda
  have hR := PullThrough.Operator.cutoffAuxiliaryResolvent_continuous 1 e (by norm_num) he g hg hs Lambda
  have hi : Continuous (fun p : Fock.Momentum =>
      ⟪v,Cutoff.Inverse.resolvent 1 e p he Lambda g hg hs v⟫_ℂ) :=
    continuous_const.inner (𝕜 := ℂ) (hR.clm_apply continuous_const)
  have heq : (fun p : Fock.Momentum => cutoffThresholdDiagonal e he g hg hs Lambda p) =
      (fun p : Fock.Momentum => ⟪v,Cutoff.Inverse.resolvent 1 e p he Lambda g hg hs v⟫_ℂ) := by
    funext p
    rw [cutoffThresholdDiagonal_hilbert]
    change ⟪(v : Fock.Space),Cutoff.Inverse.extendedResolvent 1 e p he Lambda g hg hs (v : Fock.Space)⟫_ℂ = _
    rw [Cutoff.Inverse.extendedResolvent_on_high]
    rfl
  rw [heq]
  exact hi

private theorem scalar_diagonal_integrable (D : Fock.Momentum → ℂ)
    (hD : Measurable D) (B : ℝ) (hB : ∀ q, ‖D q‖ ≤ B) (f h : Fock.OneParticleSpace) :
    Integrable (fun q => (starRingEnd ℂ) (f q)*D q*h q) volume := by
  have hmajor := (L2.integrable_inner (𝕜 := ℂ) f h).norm.const_mul B
  have hm : AEStronglyMeasurable (fun q => (starRingEnd ℂ) (f q)*D q*h q) volume :=
    ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)).mul
      hD.aestronglyMeasurable).mul (Lp.aestronglyMeasurable h)
  apply hmajor.mono' hm
  exact Filter.Eventually.of_forall (fun q => by
    simp only [norm_mul,RCLike.norm_conj,RCLike.inner_apply']
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB q) (norm_nonneg (f q))) (norm_nonneg (h q))
    exact hb.trans_eq (by ring))

theorem cutoffThresholdDiagonal_integrable (Lambda : Analysis.PositiveCutoff) (f h : Fock.OneParticleSpace) :
    Integrable (fun q => (starRingEnd ℂ) (f q)*cutoffThresholdDiagonal e he g hg hs Lambda q*h q) volume := by
  obtain ⟨C,hC,hBound⟩ := cutoffThresholdDiagonal_uniform
  exact scalar_diagonal_integrable _ (cutoffThresholdDiagonal_continuous e he g hg hs Lambda).measurable
    (C*g^2) (fun q => hBound g e he hg hs Lambda q) f h

theorem singularThresholdDiagonal_integrable (f h : Fock.OneParticleSpace) :
    Integrable (fun q => (starRingEnd ℂ) (f q)*(-(Resolvent.Auxiliary.selfEnergy e q he g hg hs : ℂ))*h q) volume := by
  obtain ⟨C,hC,hBound⟩ := SelfEnergy.value_uniform_bound
  have hd : Continuous (fun q : Fock.Momentum => -(Resolvent.Auxiliary.selfEnergy e q he g hg hs : ℂ)) :=
    (Complex.continuous_ofReal.comp (SelfEnergy.value_contDiff g e he hg hs).continuous).neg
  apply scalar_diagonal_integrable _ hd.measurable (C*g^2) _ f h
  intro q
  simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs] using hBound g e q he hg hs

theorem cutoffThresholdDiagonal_shift_integrable (Lambda : Analysis.PositiveCutoff)
    (P : Fock.Momentum) (f h : Fock.OneParticleSpace) :
    Integrable (fun q => (starRingEnd ℂ) (f q)*cutoffThresholdDiagonal e he g hg hs Lambda (q-P)*h q) volume := by
  obtain ⟨C,hC,hBound⟩ := cutoffThresholdDiagonal_uniform
  have hd : Continuous (fun q : Fock.Momentum => cutoffThresholdDiagonal e he g hg hs Lambda (q-P)) :=
    (cutoffThresholdDiagonal_continuous e he g hg hs Lambda).comp (continuous_id.sub continuous_const)
  exact scalar_diagonal_integrable _ hd.measurable (C*g^2)
    (fun q => hBound g e he hg hs Lambda (q-P)) f h

theorem singularThresholdDiagonal_shift_integrable (P : Fock.Momentum) (f h : Fock.OneParticleSpace) :
    Integrable (fun q => (starRingEnd ℂ) (f q)*(-(Resolvent.Auxiliary.selfEnergy e (q-P) he g hg hs : ℂ))*h q) volume := by
  obtain ⟨C,hC,hBound⟩ := SelfEnergy.value_uniform_bound
  have hd : Continuous (fun q : Fock.Momentum => -(Resolvent.Auxiliary.selfEnergy e (q-P) he g hg hs : ℂ)) :=
    ((Complex.continuous_ofReal.comp (SelfEnergy.value_contDiff g e he hg hs).continuous).neg).comp
      (continuous_id.sub continuous_const)
  apply scalar_diagonal_integrable _ hd.measurable (C*g^2) _ f h
  intro q
  simpa only [norm_neg,Complex.norm_real,Real.norm_eq_abs] using hBound g e (q-P) he hg hs

end WeakCoupling.Kernel.Construction
