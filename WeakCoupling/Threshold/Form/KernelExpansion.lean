module

public import WeakCoupling.Threshold.Form.ProductFactorization

/-!
# Kernel Expansion

The translated kernel integral splits into a constant contribution, two source terms,
and a remainder integral.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

theorem kernel_integral_expansion (f h : Energy.OneParticleSpace 0) :
    Integrable (fun x : Fock.Momentum × Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        Kernel.Construction.thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2)
      (volume.prod volume) ∧
    (∫ x : Fock.Momentum × Fock.Momentum,
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
        Kernel.Construction.thresholdKernelC e he g hg hs P x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2 ∂volume.prod volume) =
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P f)*Energy.translatedLinearSource g P h+
      ⟪radialMap f,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*Energy.translatedLinearSource g P h+
      (starRingEnd ℂ) (Energy.translatedLinearSource g P f)*⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap h⟫_ℂ+
      ((g^2 : ℝ) : ℂ)*⟪radialMap f,Threshold.Operator.integralOperator e he g hg hs P hP (radialMap h)⟫_ℂ := by
  let I := fun (A : Fock.Momentum → Fock.Momentum → ℂ) (x : Fock.Momentum × Fock.Momentum) =>
    (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f x.1)*(Froehlich.Signed.formFactor g (x.1+P) : ℂ)*
      A x.1 x.2*(Froehlich.Signed.formFactor g (x.2+P) : ℂ)*Energy.oneParticleEmbedding 0 h x.2
  let Ic := I (fun _ _ => (Kernel.Regularity.constant e he g hg hs P : ℂ))
  let Iq := I (fun q _ => (Kernel.Regularity.psi e he g hg hs P q : ℂ))
  let Ir := I (fun _ r => (Kernel.Regularity.psi e he g hg hs P r : ℂ))
  let IF := I (fun q r => (Kernel.Regularity.remainderKernel e he g hg hs P q r : ℂ))
  let IC := I (Kernel.Construction.thresholdKernelC e he g hg hs P)
  have hc := kernelConstant_product_integral e he g hg hs P f h
  have hq := kernelPsi_left_product_integral e he g hg hs P hP f h
  have hr := kernelPsi_right_product_integral e he g hg hs P hP f h
  have hF := radialRemainder_inner_integral e he g hg hs P hP f h
  have hsum : IC = ((Ic+Iq)+Ir)+IF := by
    funext x
    simp only [IC,Ic,Iq,Ir,IF,I,Pi.add_apply,Kernel.Regularity.c_decomposition,Complex.ofReal_add]
    ring
  have hci : Integrable Ic (volume.prod volume) := hc.1
  have hqi : Integrable Iq (volume.prod volume) := hq.1
  have hri : Integrable Ir (volume.prod volume) := hr.1
  have hFi : Integrable IF (volume.prod volume) := hF.1
  have hInt : Integrable IC (volume.prod volume) := by
    rw [hsum]
    exact ((hci.add hqi).add hri).add hFi
  refine ⟨hInt,?_⟩
  have h1 : (∫ x : Fock.Momentum × Fock.Momentum,((Ic x+Iq x)+Ir x)+IF x ∂volume.prod volume) =
      (∫ x : Fock.Momentum × Fock.Momentum,(Ic x+Iq x)+Ir x ∂volume.prod volume)+
        (∫ x : Fock.Momentum × Fock.Momentum,IF x ∂volume.prod volume) := by
    simpa only [Pi.add_apply,Pi.add_def] using! integral_add ((hci.add hqi).add hri) hFi
  have h2 : (∫ x : Fock.Momentum × Fock.Momentum,(Ic x+Iq x)+Ir x ∂volume.prod volume) =
      (∫ x : Fock.Momentum × Fock.Momentum,Ic x+Iq x ∂volume.prod volume)+
        (∫ x : Fock.Momentum × Fock.Momentum,Ir x ∂volume.prod volume) := by
    simpa only [Pi.add_apply,Pi.add_def] using! integral_add (hci.add hqi) hri
  have h3 : (∫ x : Fock.Momentum × Fock.Momentum,Ic x+Iq x ∂volume.prod volume) =
      (∫ x : Fock.Momentum × Fock.Momentum,Ic x ∂volume.prod volume)+
        (∫ x : Fock.Momentum × Fock.Momentum,Iq x ∂volume.prod volume) := by
    simpa only [Pi.add_apply,Pi.add_def] using! integral_add hci hqi
  have hStart : (∫ x : Fock.Momentum × Fock.Momentum,IC x ∂volume.prod volume) =
      (∫ x : Fock.Momentum × Fock.Momentum,((Ic x+Iq x)+Ir x)+IF x ∂volume.prod volume) := by
    apply congrArg (fun A : (Fock.Momentum × Fock.Momentum) → ℂ => ∫ x,A x ∂volume.prod volume)
    simpa only [Pi.add_def] using hsum
  have hSplit : (∫ x, IC x ∂volume.prod volume) =
      (∫ x, Ic x ∂volume.prod volume)+(∫ x, Iq x ∂volume.prod volume)+
        (∫ x, Ir x ∂volume.prod volume)+(∫ x, IF x ∂volume.prod volume) :=
    hStart.trans (h1.trans (congrArg₂ (fun a b : ℂ => a+b)
      (h2.trans (congrArg₂ (fun a b : ℂ => a+b) h3 rfl)) rfl))
  exact hSplit.trans (congrArg₂ (fun a b : ℂ => a+b)
    (congrArg₂ (fun a b : ℂ => a+b)
      (congrArg₂ (fun a b : ℂ => a+b) hc.2 hq.2) hr.2) hF.2.symm)

end WeakCoupling.Threshold.Form
