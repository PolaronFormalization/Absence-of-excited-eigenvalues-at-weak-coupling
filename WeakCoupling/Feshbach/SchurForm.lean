module

public import WeakCoupling.Feshbach.OneParticleKinetic
public import WeakCoupling.Feshbach.Correction

/-!
# Schur Form

The bounded representative of the one-phonon Schur form. Its domain is the canonical
isolated one-particle energy space.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def vacuumDenominator (e eps : ℝ) (P : Fock.Momentum) : ℝ := 1+e-‖P‖^2-eps

def massOperator (P : Fock.Momentum) : Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  (Energy.oneParticleEmbedding P).adjoint.comp (Energy.oneParticleEmbedding P)

def sourceLinear (g : ℝ) (P : Fock.Momentum) : Energy.OneParticleSpace P →L[ℂ] ℂ :=
  Analysis.Forms.linearizedLoad (Energy.oneParticleSourceLoad g P)

def sourceOperator (g : ℝ) (P : Fock.Momentum) :
    Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  (sourceLinear g P).adjoint.comp (sourceLinear g P)

theorem massOperator_diagonal (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    (⟪f,massOperator P f⟫_ℂ).re = ‖Energy.oneParticleEmbedding P f‖^2 := by
  rw [massOperator,ContinuousLinearMap.comp_apply,
    (Energy.oneParticleEmbedding P).adjoint_inner_right]
  simpa only [RCLike.re_eq_complex_re] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.oneParticleEmbedding P f)).symm

theorem sourceOperator_diagonal (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    (⟪f,sourceOperator g P f⟫_ℂ).re = ‖sourceLinear g P f‖^2 := by
  rw [sourceOperator,ContinuousLinearMap.comp_apply,
    (sourceLinear g P).adjoint_inner_right]
  simpa only [RCLike.re_eq_complex_re] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) (sourceLinear g P f)).symm

theorem sourceLinear_apply (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    sourceLinear g P f = star (Energy.oneParticleSourceLoad g P f) := rfl

variable (g e eps : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e) (he : e ≤ 0)
    (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

def operator (_hdenom : 1/2 ≤ vacuumDenominator e eps P) :
    Energy.OneParticleSpace P →L[ℂ] Energy.OneParticleSpace P :=
  1 + ((eps-e-1 : ℝ) : ℂ) • massOperator P -
    correction g e eps P hg heLower he heps hsmall +
      (((vacuumDenominator e eps P)⁻¹ : ℝ) : ℂ) • sourceOperator g P

theorem diagonal
    (hdenom : 1/2 ≤ vacuumDenominator e eps P) (f : Energy.OneParticleSpace P) :
    (⟪f,operator g e eps P hg heLower he heps hsmall hdenom f⟫_ℂ).re =
      kineticNorm P f ^ 2 + (eps-e)*‖Energy.oneParticleEmbedding P f‖^2 -
        (⟪f,correction g e eps P hg heLower he heps hsmall f⟫_ℂ).re +
          ‖sourceLinear g P f‖^2/vacuumDenominator e eps P := by
  have hi : (⟪f,f⟫_ℂ).re = ‖f‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  simp only [operator,add_apply,sub_apply,
    one_apply_eq_self,smul_apply,inner_add_right,inner_sub_right,
    inner_smul_right,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hi]
  rw [massOperator_diagonal,sourceOperator_diagonal,kineticNorm_identity]
  simp only [div_eq_mul_inv]
  ring

end WeakCoupling.Feshbach
