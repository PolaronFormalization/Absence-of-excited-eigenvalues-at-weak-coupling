module

public import WeakCoupling.Threshold.Form.RemainderPairing

/-!
# Source Pairings

The linear source integrals equal Hilbert-space pairings with the radial images and the
threshold source vector.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

theorem translatedLinearSource_star_integral (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*(Froehlich.Signed.formFactor g (q+P) : ℂ)) volume ∧
    (starRingEnd ℂ) (Energy.translatedLinearSource g P f) =
      ∫ q : Fock.Momentum,(starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*(Froehlich.Signed.formFactor g (q+P) : ℂ) := by
  refine ⟨Energy.translatedSourceLoad_integrable g P f,?_⟩
  have h : (starRingEnd ℂ) (Energy.translatedLinearSource g P f) = Energy.translatedSourceLoad g P f := by
    change star (star (Energy.translatedSourceLoad g P f)) = Energy.translatedSourceLoad g P f
    exact star_star _
  exact h.trans (Energy.translatedSourceLoad_integral g P f)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

private theorem source_pairing_scalar (q : Fock.Momentum) (hq : q ≠ 0) (z : ℂ) :
    (starRingEnd ℂ) (Threshold.Operator.sourceCoefficient e he g hg hs P q)*((‖q‖ : ℂ)*z) =
      (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*z := by
  simp only [Threshold.Operator.sourceCoefficient,map_mul,Complex.conj_ofReal]
  calc
    _ = ((g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ))*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*z := by ring
    _ = _ := by rw [radialWeightedSource_factor g P q hq]

private theorem source_pairing_scalar_reverse (q : Fock.Momentum) (hq : q ≠ 0) (z : ℂ) :
    (starRingEnd ℂ) ((‖q‖ : ℂ)*z)*Threshold.Operator.sourceCoefficient e he g hg hs P q =
      (starRingEnd ℂ) z*(Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ) := by
  simp only [Threshold.Operator.sourceCoefficient,map_mul,Complex.conj_ofReal]
  calc
    _ = (starRingEnd ℂ) z*((g : ℂ)*(Analysis.Measure.wDensity P q : ℂ)*(‖q‖ : ℂ))*(Kernel.Regularity.psi e he g hg hs P q : ℂ) := by ring
    _ = _ := by rw [radialWeightedSource_factor g P q hq]

theorem kernelSource_inner_radial_integral (f : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*
      Energy.oneParticleEmbedding 0 f q) volume ∧
    ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap f⟫_ℂ =
      ∫ q : Fock.Momentum,(Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*
        Energy.oneParticleEmbedding 0 f q := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (Threshold.Operator.sourceVector e he g hg hs P hP) (radialMap f)
  have hp : (fun q : Fock.Momentum => ⟪Threshold.Operator.sourceVector e he g hg hs P hP q,radialMap f q⟫_ℂ) =ᵐ[volume]
      (fun q => (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)*Energy.oneParticleEmbedding 0 f q) := by
    filter_upwards [Threshold.Operator.sourceVector_ae e he g hg hs P hP,radialMap_ae f,
      (volume : Measure Fock.Momentum).ae_ne 0] with q hb hu hq
    rw [hb,hu,RCLike.inner_apply']
    exact source_pairing_scalar e he g hg hs P q hq (Energy.oneParticleEmbedding 0 f q)
  refine ⟨hi.congr hp,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hp

theorem radial_inner_kernelSource_integral (f : Energy.OneParticleSpace 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)) volume ∧
    ⟪radialMap f,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ =
      ∫ q : Fock.Momentum,(starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ) := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (radialMap f) (Threshold.Operator.sourceVector e he g hg hs P hP)
  have hp : (fun q : Fock.Momentum => ⟪radialMap f q,Threshold.Operator.sourceVector e he g hg hs P hP q⟫_ℂ) =ᵐ[volume]
      (fun q => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
        (Froehlich.Signed.formFactor g (q+P) : ℂ)*(Kernel.Regularity.psi e he g hg hs P q : ℂ)) := by
    filter_upwards [Threshold.Operator.sourceVector_ae e he g hg hs P hP,radialMap_ae f,
      (volume : Measure Fock.Momentum).ae_ne 0] with q hb hu hq
    rw [hu,hb,RCLike.inner_apply']
    exact source_pairing_scalar_reverse e he g hg hs P q hq (Energy.oneParticleEmbedding 0 f q)
  refine ⟨hi.congr hp,?_⟩
  rw [L2.inner_def]
  exact integral_congr_ae hp

end WeakCoupling.Threshold.Form
