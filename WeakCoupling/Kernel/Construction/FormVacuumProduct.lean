module

public import WeakCoupling.Feshbach.SchurForm
public import WeakCoupling.Energy.Source
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The vacuum contribution as a product integral

The vacuum source functional has an absolutely integrable one-particle formula. Its rank-one operator pairing is therefore an absolutely convergent double product integral.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem isolatedSource_integral (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Integrable (fun k => (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*(Froehlich.Signed.formFactor g k : ℂ)) volume ∧
    Energy.oneParticleSourceLoad g P f =
      ∫ k, (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*(Froehlich.Signed.formFactor g k : ℂ) := by
  exact ⟨Energy.weightedSource_pairing_integrable (Energy.oneParticleWeight P)
      (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P)
      (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (Energy.source_quotient_memLp g P) f,
    Energy.weightedSourceLoad_integral (Energy.oneParticleWeight P)
      (Energy.oneParticleWeight_measurable P) (Energy.oneParticleWeight_ge_one P)
      (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (Energy.source_quotient_memLp g P) f⟩

theorem onePhononSourceLinear_integral (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    Integrable (fun k => (Froehlich.Signed.formFactor g k : ℂ)*Energy.oneParticleEmbedding P f k) volume ∧
    Feshbach.sourceLinear g P f = ∫ k, (Froehlich.Signed.formFactor g k : ℂ)*Energy.oneParticleEmbedding P f k := by
  have h := isolatedSource_integral g P f
  have hv : AEStronglyMeasurable (fun k : Fock.Momentum => (Froehlich.Signed.formFactor g k : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp (Interaction.formFactor_measurable g)).aestronglyMeasurable
  constructor
  · apply h.1.norm.mono' (hv.mul (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding P f)))
    exact Filter.Eventually.of_forall (fun k => by
      simp only [Pi.mul_apply,norm_mul,Complex.norm_conj]
      exact le_of_eq (mul_comm _ _))
  · rw [Feshbach.sourceLinear_apply,h.2,Complex.star_def,←integral_conj]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun k => by
      simp only [map_mul,Complex.conj_conj,Complex.conj_ofReal]
      ring)

theorem onePhononSourceOperator_product_integral (g : ℝ) (P : Fock.Momentum)
    (f h : Energy.OneParticleSpace P) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ)*
        (Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P h x.2) (volume.prod volume) ∧
    ⟪f,Feshbach.sourceOperator g P h⟫_ℂ =
      ∫ x : Fock.Momentum × Fock.Momentum,
        (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ)*
          (Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P h x.2 ∂volume.prod volume := by
  have hf := isolatedSource_integral g P f
  have hh := onePhononSourceLinear_integral g P h
  have hrow : (fun x : Fock.Momentum × Fock.Momentum =>
      ((starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ))*
        ((Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P h x.2)) =ᵐ[volume.prod volume]
      (fun x => (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)*(Froehlich.Signed.formFactor g x.1 : ℂ)*
        (Froehlich.Signed.formFactor g x.2 : ℂ)*Energy.oneParticleEmbedding P h x.2) :=
    Filter.Eventually.of_forall (fun x => by ring)
  constructor
  · exact (hf.1.mul_prod hh.1).congr hrow
  · have hstar : (starRingEnd ℂ) (Feshbach.sourceLinear g P f) = Energy.oneParticleSourceLoad g P f := by
      rw [Feshbach.sourceLinear_apply]
      simp only [starRingEnd_apply,star_star]
    rw [Feshbach.sourceOperator,ContinuousLinearMap.comp_apply,
      (Feshbach.sourceLinear g P).adjoint_inner_right,RCLike.inner_apply',hstar,hf.2,hh.2]
    have hprod := integral_prod_mul (μ := (volume : Measure Fock.Momentum)) (ν := (volume : Measure Fock.Momentum))
      (fun k : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding P f k)*(Froehlich.Signed.formFactor g k : ℂ))
      (fun k : Fock.Momentum => (Froehlich.Signed.formFactor g k : ℂ)*Energy.oneParticleEmbedding P h k)
    exact hprod.symm.trans (integral_congr_ae hrow)

end WeakCoupling.Kernel.Construction
