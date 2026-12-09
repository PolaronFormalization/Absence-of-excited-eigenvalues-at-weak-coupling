module

public import WeakCoupling.GroundSource.Identity.Singular
public import WeakCoupling.Threshold.Form.SourcePairings

/-!
# Collecting the scalar source terms

The scalar lambda terms are collected into the zero-momentum source equation. The
algebra uses division by the positive shifted reference energy.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

/-- Collecting the true lambda source uses only division by 1+e. -/
theorem right_source_collected (w : Energy.OneParticleSpace 0) :
    GroundSource.Identity.rightLoad e he g hg hs w-((e/(1+e) : ℝ) : ℂ)*
      (starRingEnd ℂ) (Energy.translatedLinearSource g 0 w) =
      (Kernel.Regularity.constant e he g hg hs 0 : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g 0 w)+
        ⟪Threshold.Form.radialMap w,Threshold.Operator.sourceVector e he g hg hs 0 (by simp)⟫_ℂ := by
  let A : ℂ := ((Kernel.Regularity.constant e he g hg hs 0+e/(1+e) : ℝ) : ℂ)
  let base := fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 w q)*(Froehlich.Signed.formFactor g q : ℂ)
  let psi := fun q : Fock.Momentum => base q*(Kernel.Regularity.psi e he g hg hs 0 q : ℂ)
  have ht : 1+e ≠ 0 := by linarith [he.1]
  have hscalar (q : Fock.Momentum) : (1-(GroundSource.lambda e he g hg hs q : ℂ)) =
      A+(Kernel.Regularity.psi e he g hg hs 0 q : ℂ) := by
    have hreal : 1-GroundSource.lambda e he g hg hs q =
        Kernel.Regularity.constant e he g hg hs 0+e/(1+e)+Kernel.Regularity.psi e he g hg hs 0 q := by
      rw [GroundSource.kernelConstant_zero_lambda,GroundSource.kernelPsi_zero_lambda]
      field_simp [ht]
      ring
    simpa only [A,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_add] using
      congrArg (fun r : ℝ => (r : ℂ)) hreal
  have hb := Threshold.Form.translatedLinearSource_star_integral g 0 w
  have hp := Threshold.Form.radial_inner_kernelSource_integral e he g hg hs 0 (by simp) w
  have hbi : Integrable base volume := by simpa only [base,add_zero] using hb.1
  have hpi : Integrable psi volume := by simpa only [psi,base,add_zero] using hp.1
  have hbe : (starRingEnd ℂ) (Energy.translatedLinearSource g 0 w) = ∫ q : Fock.Momentum,base q := by
    simpa only [base,add_zero] using hb.2
  have hpe : ⟪Threshold.Form.radialMap w,Threshold.Operator.sourceVector e he g hg hs 0 (by simp)⟫_ℂ =
      ∫ q : Fock.Momentum,psi q := by simpa only [psi,base,add_zero] using hp.2
  have hright := (GroundSource.Identity.right_load_integral e he g hg hs w).2
  have heq : GroundSource.Identity.rightLoad e he g hg hs w = A*(∫ q : Fock.Momentum,base q)+(∫ q : Fock.Momentum,psi q) := by
    calc
      _ = ∫ q : Fock.Momentum,A*base q+psi q := hright.trans (integral_congr_ae
        (Filter.Eventually.of_forall (fun q => by
          change base q*(1-(GroundSource.lambda e he g hg hs q : ℂ)) = _
          rw [hscalar]
          dsimp only [psi]
          ring)))
      _ = _ := by rw [integral_add (hbi.const_mul A) hpi,integral_const_mul]
  rw [heq,←hbe,←hpe]
  simp only [A,Complex.ofReal_add]
  ring

end WeakCoupling.GroundSource.Saturation
