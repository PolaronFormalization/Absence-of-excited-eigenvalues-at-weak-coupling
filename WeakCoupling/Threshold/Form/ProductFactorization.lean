module

public import WeakCoupling.Threshold.Form.SourcePairings
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product Factorization

The constant and separated source terms in the two-variable kernel integral factor into
products of one-variable integrals.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

theorem kernelConstant_product_integral (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.constant e he g hg hs P : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2)
      (volume.prod volume) ∧
    (∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.constant e he g hg hs P : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume) =
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P f)*Energy.translatedLinearSource g P h := by
  let A := fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*(Froehlich.Signed.formFactor g (q+P) : ℂ)
  let B := fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)*Energy.oneParticleEmbedding 0 h q
  let c := (Kernel.Regularity.constant e he g hg hs P : ℂ)
  have hA := translatedLinearSource_star_integral g P f
  have hB := Energy.translatedLinearSource_integrable g P h
  have hi := (hA.1.mul_prod hB).const_mul c
  have hp : (fun x : Fock.Momentum × Fock.Momentum => c*(A x.1*B x.2)) =ᵐ[volume.prod volume]
      (fun x => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.constant e he g hg hs P : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2) :=
    Eventually.of_forall (fun x => by dsimp [A,B,c]; ring)
  refine ⟨hi.congr hp,?_⟩
  calc
    _ = ∫ x : Fock.Momentum × Fock.Momentum,c*(A x.1*B x.2) ∂volume.prod volume := (integral_congr_ae hp).symm
    _ = c*(∫ x : Fock.Momentum × Fock.Momentum,A x.1*B x.2 ∂volume.prod volume) := integral_const_mul _ _
    _ = c*((∫ q : Fock.Momentum,A q)*(∫ r : Fock.Momentum,B r)) := congrArg (fun z : ℂ => c*z)
      (integral_prod_mul (μ := (volume : Measure Fock.Momentum)) (ν := (volume : Measure Fock.Momentum)) A B)
    _ = _ := (congrArg (fun z : ℂ => c*z)
      (congrArg₂ (fun a b : ℂ => a*b) hA.2.symm (Energy.translatedLinearSource_integral g P h).symm)).trans
        (mul_assoc _ _ _).symm

theorem kernelPsi_left_product_integral (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.1 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2)
      (volume.prod volume) ∧
    (∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.1 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume) =
      ⟪radialMap f,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*Energy.translatedLinearSource g P h := by
  let A := fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
    (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)
  let B := fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)*Energy.oneParticleEmbedding 0 h q
  have hA := radial_inner_kernelSource_integral e he g hg hs P hP f
  have hB := Energy.translatedLinearSource_integrable g P h
  have hp : (fun x : Fock.Momentum × Fock.Momentum => A x.1*B x.2) =ᵐ[volume.prod volume]
      (fun x => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.1 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2) :=
    Eventually.of_forall (fun x => by dsimp [A,B]; ring)
  refine ⟨(hA.1.mul_prod hB).congr hp,?_⟩
  calc
    _ = ∫ x : Fock.Momentum × Fock.Momentum,A x.1*B x.2 ∂volume.prod volume := (integral_congr_ae hp).symm
    _ = (∫ q : Fock.Momentum,A q)*(∫ r : Fock.Momentum,B r) := integral_prod_mul _ _
    _ = _ := congrArg₂ (fun a b : ℂ => a*b) hA.2.symm (Energy.translatedLinearSource_integral g P h).symm

theorem kernelPsi_right_product_integral (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2)
      (volume.prod volume) ∧
    (∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume) =
      (starRingEnd ℂ) (Energy.translatedLinearSource g P f)*⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap h⟫_ℂ := by
  let A := fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*(Froehlich.Signed.formFactor g (q+P) : ℂ)
  let B := fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*Energy.oneParticleEmbedding 0 h q
  have hA := translatedLinearSource_star_integral g P f
  have hB := kernelSource_inner_radial_integral e he g hg hs P hP h
  have hp : (fun x : Fock.Momentum × Fock.Momentum => A x.1*B x.2) =ᵐ[volume.prod volume]
      (fun x => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        (Kernel.Regularity.psi e he g hg hs P x.2 : ℂ)*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2) :=
    Eventually.of_forall (fun x => by dsimp [A,B]; ring)
  refine ⟨(hA.1.mul_prod hB.1).congr hp,?_⟩
  calc
    _ = ∫ x : Fock.Momentum × Fock.Momentum,A x.1*B x.2 ∂volume.prod volume := (integral_congr_ae hp).symm
    _ = (∫ q : Fock.Momentum,A q)*(∫ r : Fock.Momentum,B r) := integral_prod_mul _ _
    _ = _ := congrArg₂ (fun a b : ℂ => a*b) hA.2.symm hB.2.symm

end WeakCoupling.Threshold.Form
