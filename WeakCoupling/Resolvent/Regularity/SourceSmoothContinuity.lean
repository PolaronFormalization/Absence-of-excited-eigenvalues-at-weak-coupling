module

public import WeakCoupling.Resolvent.Regularity.SourceSmoothDerivative
public import WeakCoupling.Resolvent.Weights.WeightedScalarJointBounds

/-!
# Continuity of source derivatives in L²

A local first-difference bound with an integrable square majorant gives joint L² continuity of the source derivative family.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Regularity

def sourceJetJointCoefficient (r : ℕ) : ℝ :=
  ‖Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3‖*Analysis.WeightCalculus.scalarDerivativeCoefficientBound (r+1)*
    (1+Resolvent.Weights.euclideanChartInverseNorm)

theorem sourceJetChartFunction_joint_difference (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (p q r : Fin 3 → ℝ)
    (hq : q ∈ Metric.closedBall p 1) (hr : r ∈ Metric.closedBall p 1) (k : Fock.Momentum) :
    ‖sourceJetChartFunction is g e r k-sourceJetChartFunction is g e q k‖ ≤
      (sourceJetJointCoefficient is.length*‖r-q‖)*‖sourceJetChartFunction [] g e p k‖ := by
  let p0 := (EuclideanSpace.equiv (Fin 3) ℝ).symm p
  let K : Fock.Configuration 1 := fun _ => k
  let W := Resolvent.Auxiliary.weight 1 e p0 1 K
  let R := Resolvent.Weights.auxiliaryInverseWeightJetChart is 1 e r 1 K-Resolvent.Weights.auxiliaryInverseWeightJetChart is 1 e q 1 K
  have hW : 0 < W := zero_lt_one.trans_le (Resolvent.Auxiliary.weight_ge_one 1 1 e p0 he K)
  have hscalar := Resolvent.Weights.auxiliaryFixedWeightJetChart_joint_lipschitzOn is 1 1 e p0 he K p q r hq hr
  have hscalar' : |W*R| ≤ sourceJetJointCoefficient is.length*‖r-q‖ := by
    simpa only [p0,W,R,sourceJetJointCoefficient,sub_self,norm_zero,add_zero] using! hscalar
  have hR : |R| ≤ (sourceJetJointCoefficient is.length*‖r-q‖)*W⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hW).mpr
    have hT : W*|R| ≤ sourceJetJointCoefficient is.length*‖r-q‖ := by
      simpa only [abs_mul,abs_of_pos hW] using hscalar'
    simpa only [mul_comm W] using hT
  have heq : sourceJetChartFunction is g e r k-sourceJetChartFunction is g e q k =
      (R : ℂ)*(Froehlich.Signed.formFactor g k : ℂ) := by
    simp only [sourceJetChartFunction,sourceJetFunction,R,
      Resolvent.Weights.auxiliaryInverseWeightJetChart,K,Complex.ofReal_sub]
    ring
  have hbase : ‖sourceJetChartFunction [] g e p k‖ = W⁻¹*‖(Froehlich.Signed.formFactor g k : ℂ)‖ := by
    change ‖(Resolvent.Weights.auxiliaryInverseWeightJet [] 1 e p0 1 K : ℂ)*(Froehlich.Signed.formFactor g k : ℂ)‖ = _
    rw [Resolvent.Weights.auxiliaryInverseWeightJet_nil 1 1 e p0 he K,norm_mul,
      Complex.norm_real W⁻¹,Real.norm_eq_abs W⁻¹,abs_of_pos (inv_pos.mpr hW)]
  rw [heq,norm_mul,Complex.norm_real R,Real.norm_eq_abs R,hbase]
  calc
    _ ≤ ((sourceJetJointCoefficient is.length*‖r-q‖)*W⁻¹)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ = _ := by ring

theorem sourceJetChartL2_joint_lipschitzOn (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (p q r : Fin 3 → ℝ)
    (hq : q ∈ Metric.closedBall p 1) (hr : r ∈ Metric.closedBall p 1) :
    ‖sourceJetChartL2 is g e r he-sourceJetChartL2 is g e q he‖ ≤
      (sourceJetJointCoefficient is.length*‖sourceJetChartL2 [] g e p he‖)*‖r-q‖ := by
  calc
    _ ≤ (sourceJetJointCoefficient is.length*‖r-q‖)*‖sourceJetChartL2 [] g e p he‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [sourceJetChartL2_ae is g e r he,sourceJetChartL2_ae is g e q he,
        sourceJetChartL2_ae [] g e p he,
        Lp.coeFn_sub (sourceJetChartL2 is g e r he) (sourceJetChartL2 is g e q he)]
          with k hR hQ hbase hsub
      rw [hsub]
      change ‖sourceJetChartL2 is g e r he k-sourceJetChartL2 is g e q he k‖ ≤ _
      rw [hR,hQ,hbase]
      exact sourceJetChartFunction_joint_difference is g e he p q r hq hr k
    _ = _ := by ring

theorem sourceJetChartL2_continuous (is : List (Fin 3)) (g e : ℝ) (he : e ≤ 0) :
    Continuous (fun q : Fin 3 → ℝ => sourceJetChartL2 is g e q he) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let C := sourceJetJointCoefficient is.length*‖sourceJetChartL2 [] g e p he‖
  have hE : 0 ≤ Resolvent.Weights.euclideanChartInverseNorm :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.opNorm_nonneg
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (mul_nonneg (Analysis.Calculus.coordinateDerivativeAssembler (E := ℝ) 3).opNorm_nonneg
      (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative _)) (by positivity)) (norm_nonneg _)
  have hLip : LipschitzOnWith ⟨C,hC⟩ (fun q => sourceJetChartL2 is g e q he)
      (Metric.closedBall p 1) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro q hq r hr
    simpa only [NNReal.coe_mk,C] using! sourceJetChartL2_joint_lipschitzOn is g e he p r q hr hq
  exact hLip.continuousOn.continuousAt (Metric.closedBall_mem_nhds p (by norm_num))

end WeakCoupling.Resolvent.Regularity
