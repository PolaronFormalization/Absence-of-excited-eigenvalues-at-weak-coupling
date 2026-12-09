module

public import WeakCoupling.Resolvent.Regularity.SourceJetsL2

/-!
# Uniform bounds for source derivatives

A shifted radial-weight majorant controls the squared one-particle source derivatives. Integrating that majorant gives uniform L² bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Resolvent.Regularity

theorem sourceJetFunction_nil (g e : ℝ) (p k : Fock.Momentum) (he : e ≤ 0) :
    sourceJetFunction [] g e p k =
      (Froehlich.Signed.formFactor g k : ℂ)/(Resolvent.Auxiliary.weight 1 e p 1 (fun _ => k) : ℂ) := by
  rw [sourceJetFunction,Resolvent.Weights.auxiliaryInverseWeightJet_nil 1 1 e p he]
  rw [Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

theorem sourceJet_squared_majorant_integrable (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0) :
    Integrable (fun k : Fock.Momentum => ‖sourceJetFunction [] g e p k‖^2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (sourceJetFunction_measurable [] g e p).aestronglyMeasurable).mp
      (sourceJetFunction_memLp [] g e p he)

theorem sourceJets_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (is : List (Fin 3)) (g e : ℝ) (p : Fock.Momentum) (he : e ≤ 0),
      ‖sourceJetL2 is g e p he‖ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*C*|g| := by
  obtain ⟨Cv,hCv,hv⟩ := Energy.sourceLoads_uniform_bound
  refine ⟨Real.sqrt Cv,Real.sqrt_pos.mpr hCv,?_⟩
  intro is g e p he
  let z := Energy.weightedSourceCoordinate (Energy.oneParticleWeight (-p))
    (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (Energy.source_quotient_memLp g (-p))
  have hzsq : ‖z‖^2 ≤ Cv*g^2 := by
    have h := (hv g (-p)).1
    rw [Energy.oneParticleSourceLoad,Energy.weightedSourceLoad_norm] at h
    exact h
  have hz : ‖z‖ ≤ Real.sqrt Cv*|g| := by
    apply (sq_le_sq₀ (norm_nonneg z) (mul_nonneg (Real.sqrt_nonneg Cv) (abs_nonneg g))).mp
    rw [mul_pow,Real.sq_sqrt hCv.le,sq_abs]
    exact hzsq
  have hj := sourceJetL2_norm_le_reference is g e p he
  exact hj.trans (by
    change Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*‖z‖ ≤ _
    calc
      _ ≤ Analysis.WeightCalculus.scalarDerivativeCoefficientBound is.length*(Real.sqrt Cv*|g|) :=
        mul_le_mul_of_nonneg_left hz (Analysis.WeightCalculus.scalarDerivativeCoefficientBound_nonnegative is.length)
      _ = _ := by ring)

end WeakCoupling.Resolvent.Regularity
