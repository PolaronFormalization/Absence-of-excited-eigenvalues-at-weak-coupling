module

public import WeakCoupling.Feshbach.SchurForm
public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.Energy.Translation

/-!
# The one-particle threshold forms

The untranslated threshold form is the one-particle Schur form at the reference ground energy plus one. Its translated version is pulled back to the fixed zero-momentum energy space, with the vacuum denominator bounded away from zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem thresholdForm_denominator (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) :
    (1/2 : ℝ) ≤ Feshbach.vacuumDenominator e 0 P := by
  have h := thresholdKernel_denominator_lower e he P hP
  change (1/2 : ℝ) ≤ 1+e-‖P‖^2-0
  linarith

def untranslatedThresholdForm (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace P) : ℂ :=
  ⟪f,Feshbach.operator g e 0 P hquarter heLower he.2 (by norm_num) hquadratic
    (thresholdForm_denominator e he P hP) h⟫_ℂ

def translatedThresholdForm (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace 0) : ℂ :=
  untranslatedThresholdForm e he g hquarter heLower hquadratic P hP
    ((Energy.translation P).symm f) ((Energy.translation P).symm h)

theorem onePhononMassOperator_pairing (P : Fock.Momentum) (f h : Energy.OneParticleSpace P) :
    ⟪f,Feshbach.massOperator P h⟫_ℂ =
      ⟪Energy.oneParticleEmbedding P f,Energy.oneParticleEmbedding P h⟫_ℂ := by
  rw [Feshbach.massOperator,ContinuousLinearMap.comp_apply,
    (Energy.oneParticleEmbedding P).adjoint_inner_right]

theorem untranslatedThresholdForm_components (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace P) :
    untranslatedThresholdForm e he g hquarter heLower hquadratic P hP f h =
      (⟪f,h⟫_ℂ-((1+e : ℝ) : ℂ)*⟪Energy.oneParticleEmbedding P f,Energy.oneParticleEmbedding P h⟫_ℂ) -
      ⟪f,Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic h⟫_ℂ +
      (((1+e-‖P‖^2)⁻¹ : ℝ) : ℂ)*⟪f,Feshbach.sourceOperator g P h⟫_ℂ := by
  simp only [untranslatedThresholdForm,Feshbach.operator,add_apply,
    sub_apply,one_apply_eq_self,smul_apply,
    inner_add_right,inner_sub_right,inner_smul_right,onePhononMassOperator_pairing,
    Feshbach.vacuumDenominator,sub_zero,zero_sub,Complex.ofReal_sub,Complex.ofReal_neg,
    Complex.ofReal_add,Complex.ofReal_one]
  ring

end WeakCoupling.Kernel.Construction
