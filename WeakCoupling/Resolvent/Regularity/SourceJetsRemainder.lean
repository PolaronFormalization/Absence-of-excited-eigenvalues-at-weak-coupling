module

public import WeakCoupling.Resolvent.Regularity.SourceJetsBounds
public import WeakCoupling.Resolvent.Weights.WeightedScalarRemainder

/-!
# Pointwise source Taylor bounds

The coordinate Taylor remainder of each source derivative has a quadratic bound with an explicit square-integrable majorant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Regularity

def sourceJetChartFunction (is : List (Fin 3)) (g e : ℝ)
    (q : Fin 3 → ℝ) (k : Fock.Momentum) : ℂ :=
  sourceJetFunction is g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) k

def sourceJetRemainderCoefficient (r : ℕ) : ℝ :=
  Analysis.WeightCalculus.scalarDerivativeCoefficientBound (r+2)*(1+Resolvent.Weights.euclideanChartInverseNorm)/2

theorem sourceJetChartFunction_coordinate_remainder (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (q : Fin 3 → ℝ) (i : Fin 3) (t : ℝ)
    (ht : |t-q i| ≤ 1) (k : Fock.Momentum) :
    ‖sourceJetChartFunction is g e (Function.update q i t) k-
      sourceJetChartFunction is g e q k-
      (t-q i) • sourceJetChartFunction (i::is) g e q k‖ ≤
      (sourceJetRemainderCoefficient is.length*|t-q i|^2)*
        ‖sourceJetChartFunction [] g e q k‖ := by
  let p := (EuclideanSpace.equiv (Fin 3) ℝ).symm q
  let K : Fock.Configuration 1 := fun _ => k
  let W := Resolvent.Auxiliary.weight 1 e p 1 K
  let R := Resolvent.Weights.auxiliaryInverseWeightJetChart is 1 e (Function.update q i t) 1 K-
    Resolvent.Weights.auxiliaryInverseWeightJetChart is 1 e q 1 K-
    (t-q i)*Resolvent.Weights.auxiliaryInverseWeightJetChart (i::is) 1 e q 1 K
  have hW : 0 < W := zero_lt_one.trans_le (Resolvent.Auxiliary.weight_ge_one 1 1 e p he K)
  have hTaylor := Resolvent.Weights.auxiliaryInverseWeightJetChart_fixed_weight_remainder is 1 1 e he p q K i t ht
  have hTaylor' : |W*R| ≤ sourceJetRemainderCoefficient is.length*|t-q i|^2 := by
    simpa only [p,W,R,sourceJetRemainderCoefficient,sub_self,norm_zero,add_zero] using! hTaylor
  have hR : |R| ≤ (sourceJetRemainderCoefficient is.length*|t-q i|^2)*W⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ hW).mpr
    have hT : W*|R| ≤ sourceJetRemainderCoefficient is.length*|t-q i|^2 := by
      simpa only [abs_mul,abs_of_pos hW] using hTaylor'
    simpa only [mul_comm W] using hT
  have heq : sourceJetChartFunction is g e (Function.update q i t) k-
      sourceJetChartFunction is g e q k-
      (t-q i) • sourceJetChartFunction (i::is) g e q k =
      (R : ℂ)*(Froehlich.Signed.formFactor g k : ℂ) := by
    simp only [sourceJetChartFunction,sourceJetFunction,R,
      Resolvent.Weights.auxiliaryInverseWeightJetChart,K,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  have hbase : ‖sourceJetChartFunction [] g e q k‖ = W⁻¹*‖(Froehlich.Signed.formFactor g k : ℂ)‖ := by
    change ‖(Resolvent.Weights.auxiliaryInverseWeightJet [] 1 e p 1 K : ℂ)*(Froehlich.Signed.formFactor g k : ℂ)‖ = _
    rw [Resolvent.Weights.auxiliaryInverseWeightJet_nil 1 1 e p he K,norm_mul,
      Complex.norm_real W⁻¹,Real.norm_eq_abs W⁻¹,abs_of_pos (inv_pos.mpr hW)]
  rw [heq,norm_mul,Complex.norm_real R,Real.norm_eq_abs R,hbase]
  calc
    _ ≤ ((sourceJetRemainderCoefficient is.length*|t-q i|^2)*W⁻¹)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hR (norm_nonneg _)
    _ = _ := by ring

theorem sourceJet_squared_remainder_majorant_integrable (r : ℕ)
    (g e : ℝ) (he : e ≤ 0) (q : Fin 3 → ℝ) :
    Integrable (fun k : Fock.Momentum => (sourceJetRemainderCoefficient r)^2*
      ‖sourceJetChartFunction [] g e q k‖^2) volume :=
  (sourceJet_squared_majorant_integrable g e
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he).const_mul _

end WeakCoupling.Resolvent.Regularity
