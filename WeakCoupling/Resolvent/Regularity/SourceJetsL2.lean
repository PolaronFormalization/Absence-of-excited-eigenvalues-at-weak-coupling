module

public import WeakCoupling.Resolvent.Weights.Regularity
public import WeakCoupling.Resolvent.Regularity.NormalizedSource
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# One-particle source derivatives

Multiplying the singular form factor by derivatives of the inverse weight gives measurable L² functions. Their equivalence classes define the one-particle source derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Resolvent.Regularity

theorem weight_one_particle (e : ℝ) (p k : Fock.Momentum) :
    Resolvent.Auxiliary.weight 1 e p 1 (fun _ => k) = Real.sqrt (‖k+p‖^2+1-e) := by
  rw [Resolvent.Auxiliary.weight_of_ge 1 1 e p le_rfl]
  congr 1
  simp only [Froehlich.Fiber.freeSymbol,Fock.sectorMomentum,Fin.sum_univ_one,Nat.cast_one,sub_neg_eq_add]
  ring

theorem weight_one_particle_ge_energy (e : ℝ) (he : e ≤ 0) (p k : Fock.Momentum) :
    Energy.oneParticleWeight (-p) k ≤ Resolvent.Auxiliary.weight 1 e p 1 (fun _ => k) := by
  rw [weight_one_particle,Energy.oneParticleWeight]
  apply Real.sqrt_le_sqrt
  simp only [sub_neg_eq_add]
  linarith

def sourceJetFunction (is : List (Fin 3)) (g e : ℝ) (p k : Fock.Momentum) : ℂ :=
  (Resolvent.Weights.auxiliaryInverseWeightJet is 1 e p 1 (fun _ => k) : ℂ)*(Froehlich.Signed.formFactor g k : ℂ)

theorem sourceJetFunction_measurable (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) :
    Measurable (sourceJetFunction is g e p) := by
  have hK : Measurable (fun k : Fock.Momentum => (fun _ : Fin 1 => k)) :=
    Measurable.of_eval (fun _ => measurable_id)
  exact (Complex.continuous_ofReal.measurable.comp
    ((Resolvent.Weights.auxiliaryInverseWeightJet_measurable is 1 1 e p).comp hK)).mul
      (Complex.continuous_ofReal.measurable.comp (Interaction.formFactor_measurable g))

theorem sourceJetFunction_bound (is : List (Fin 3)) (g e : ℝ)
    (p k : Fock.Momentum) (he : e ≤ 0) :
    ‖sourceJetFunction is g e p k‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*
      ‖(Froehlich.Signed.formFactor g k : ℂ)/(Energy.oneParticleWeight (-p) k : ℂ)‖ := by
  let W := Resolvent.Auxiliary.weight 1 e p 1 (fun _ => k)
  let V := Energy.oneParticleWeight (-p) k
  have hW : 0 < W := zero_lt_one.trans_le (Resolvent.Auxiliary.weight_ge_one 1 1 e p he _)
  have hV : 0 < V := zero_lt_one.trans_le (Energy.oneParticleWeight_ge_one (-p) k)
  have hInv : W⁻¹ ≤ V⁻¹ := (inv_le_inv₀ hW hV).mpr (weight_one_particle_ge_energy e he p k)
  have hc := Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length
  have hj := Resolvent.Weights.auxiliaryInverseWeightJet_relative_bound is 1 1 e p he (fun _ => k)
  change ‖(Resolvent.Weights.auxiliaryInverseWeightJet is 1 e p 1 (fun _ => k) : ℂ)*(Froehlich.Signed.formFactor g k : ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*W⁻¹)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ :=
      mul_le_mul_of_nonneg_right hj (norm_nonneg _)
    _ ≤ (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*V⁻¹)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv hc) (norm_nonneg _)
    _ = _ := by
      rw [norm_div]
      change (Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*V⁻¹)*‖(Froehlich.Signed.formFactor g k : ℂ)‖ =
        Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(‖(Froehlich.Signed.formFactor g k : ℂ)‖/‖(V : ℂ)‖)
      rw [Complex.norm_real V,Real.norm_eq_abs V,abs_of_pos hV,div_eq_mul_inv]
      ring

theorem sourceJetFunction_memLp (is : List (Fin 3)) (g e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) : MemLp (sourceJetFunction is g e p) 2 volume :=
  (Energy.source_quotient_memLp g (-p)).of_le_mul
    (sourceJetFunction_measurable is g e p).aestronglyMeasurable
    (Eventually.of_forall (fun k => sourceJetFunction_bound is g e p k he))

def sourceJetL2 (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) : Fock.OneParticleSpace :=
  (sourceJetFunction_memLp is g e p he).toLp (sourceJetFunction is g e p)

theorem sourceJetL2_ae (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    (sourceJetL2 is g e p he : Fock.Momentum → ℂ) =ᵐ[volume] sourceJetFunction is g e p :=
  (sourceJetFunction_memLp is g e p he).coeFn_toLp

theorem sourceJetL2_norm_le_reference (is : List (Fin 3)) (g e : ℝ)
    (p : Fock.Momentum) (he : e ≤ 0) :
    ‖sourceJetL2 is g e p he‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*
      ‖Energy.weightedSourceCoordinate (Energy.oneParticleWeight (-p)) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
        (Energy.source_quotient_memLp g (-p))‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sourceJetL2_ae is g e p he,
    Energy.weightedSourceCoordinate_ae (Energy.oneParticleWeight (-p)) (fun k => (Froehlich.Signed.formFactor g k : ℂ))
      (Energy.source_quotient_memLp g (-p))] with k hk href
  rw [hk,href]
  exact sourceJetFunction_bound is g e p k he

end WeakCoupling.Resolvent.Regularity
