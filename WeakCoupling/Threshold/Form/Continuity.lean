module

public import WeakCoupling.Threshold.Form.DiagonalExpansion

/-!
# Continuity

Each term in the polarized formula is jointly continuous on the full form domain.
Polarization and continuity of the threshold form decomposition.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Threshold.Form

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)

/-- Each term in the polarized formula is jointly continuous on the full form domain. -/
theorem polarized_terms_continuous :
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      ⟪radialMap fh.1,
        Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP (radialMap fh.2)⟫_ℂ) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (Kernel.Regularity.constant e he g hg hs P : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g P fh.1)*
        Energy.translatedLinearSource g P fh.2) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (starRingEnd ℂ) (Energy.translatedLinearSource g P fh.1)*
        ⟪Threshold.Operator.sourceVector e he g hg hs P hP,radialMap fh.2⟫_ℂ) ∧
    Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      ⟪radialMap fh.1,Threshold.Operator.sourceVector e he g hg hs P hP⟫_ℂ*
        Energy.translatedLinearSource g P fh.2) := by
  have hu : Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      radialMap fh.1) := radialMap.continuous.comp continuous_fst
  have hv : Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      radialMap fh.2) := radialMap.continuous.comp continuous_snd
  have hLf : Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      Energy.translatedLinearSource g P fh.1) := (Energy.translatedLinearSource g P).continuous.comp continuous_fst
  have hLh : Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      Energy.translatedLinearSource g P fh.2) := (Energy.translatedLinearSource g P).continuous.comp continuous_snd
  have hstar : Continuous (fun fh : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (starRingEnd ℂ) (Energy.translatedLinearSource g P fh.1)) := hLf.star
  have hb : Continuous (fun _ : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      Threshold.Operator.sourceVector e he g hg hs P hP) := continuous_const
  have hc : Continuous (fun _ : Energy.OneParticleSpace 0 × Energy.OneParticleSpace 0 =>
      (Kernel.Regularity.constant e he g hg hs P : ℂ)) := continuous_const
  exact ⟨hu.inner (𝕜 := ℂ) ((Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad P hP).continuous.comp hv),
    (hc.mul hstar).mul hLh,hstar.mul (hb.inner (𝕜 := ℂ) hv),(hu.inner (𝕜 := ℂ) hb).mul hLh⟩

end WeakCoupling.Threshold.Form
