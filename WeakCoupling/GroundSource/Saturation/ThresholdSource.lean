module

public import WeakCoupling.GroundSource.Saturation.ZeroTranslation
public import WeakCoupling.GroundSource.Saturation.SourcePairing

/-!
# The zero-momentum threshold source equation

The threshold source equality is proved against every one-particle energy-space test.
This is the initial weak equation for the infrared saturation argument.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

/-- The first zero-momentum source equality in the saturation proof, on all Q1 tests. -/
theorem threshold_source_pairing
    (hanchor : Resolvent.Auxiliary.selfEnergy e 0 he g hg hs = e) (w : Energy.OneParticleSpace 0) :
    Kernel.Construction.translatedThresholdForm e he g hquarter heLower hquadratic 0 (by simp)
        w (GroundSource.oneEnergy e he g hg hs) =
      GroundSource.Identity.rightLoad e he g hg hs w-
        ((e/(1+e) : ℝ) : ℂ)*(starRingEnd ℂ) (Energy.translatedLinearSource g 0 w) := by
  let f0 := GroundSource.oneEnergy e he g hg hs
  have hbase := congrArg (fun L : Analysis.Forms.ConjugateLoad (Energy.OneParticleSpace 0) => L w)
    (GroundSource.Identity.threshold_source_dual_identity e he g hg hs hquarter heLower hquadratic)
  have hbase' : ⟪w,f0⟫_ℂ-((1+e : ℝ) : ℂ)*
      ⟪Energy.oneParticleEmbedding 0 w,Energy.oneParticleEmbedding 0 f0⟫_ℂ-
      ⟪w,Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic f0⟫_ℂ =
        GroundSource.Identity.rightLoad e he g hg hs w := by
    change ⟪w,(1-(((1+e : ℝ) : ℂ) • Feshbach.massOperator 0)-
      Feshbach.correction g e 0 0 hquarter heLower he.2 (by norm_num) hquadratic) f0⟫_ℂ = _ at hbase
    simpa only [sub_apply,one_apply_eq_self,
      smul_apply,inner_sub_right,inner_smul_right,
      Kernel.Construction.onePhononMassOperator_pairing] using hbase
  have hform := Kernel.Construction.untranslatedThresholdForm_components e he g hquarter heLower hquadratic 0 (by simp) w f0
  have hell := source_linear_pairing_of_anchor e he g hg hs hanchor
  unfold Kernel.Construction.translatedThresholdForm
  rw [energyTranslation_zero_symm,energyTranslation_zero_symm]
  rw [hform,hbase',sourceOperator_zero_pairing,hell]
  simp only [norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,
    div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  ring

end WeakCoupling.GroundSource.Saturation
