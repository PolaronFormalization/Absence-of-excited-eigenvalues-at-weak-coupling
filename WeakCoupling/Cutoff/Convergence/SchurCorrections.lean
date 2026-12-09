module

public import WeakCoupling.Cutoff.Convergence.OneParticleCoordinates
public import WeakCoupling.Cutoff.Inverse.CorrectionError

/-!
# Uniform Schur corrections in one reference space

One-particle and high-energy coordinate changes express both Schur corrections in a
fixed pair of spaces. The coupling and inverse tail estimates then give an explicit
uniform operator-norm bound on momentum balls.
-/

@[expose] public section

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Cutoff.Convergence

attribute [local irreducible] Cutoff.Inverse.schurCorrection Cutoff.Inverse.singularSchurCorrection
  oneParticleChange

def schurPullback {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : E →L[ℂ] H) (D : H →L[ℂ] H) : E →L[ℂ] E :=
  L.adjoint.comp (D.comp L)

private theorem energyCorrectionPullback_pairing {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : E →L[ℂ] H) (D : H →L[ℂ] H) (f h : E) :
    ⟪f,schurPullback L D h⟫_ℂ=⟪L f,D (L h)⟫_ℂ :=
  L.adjoint_inner_right f (D (L h))

private theorem adjointPullback_error {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : E →L[ℂ] H) (D T : H →L[ℂ] H) :
    ‖schurPullback L D-schurPullback L T‖ ≤ ‖L‖^2*‖D-T‖ := by
  unfold schurPullback
  have hid : L.adjoint.comp (D.comp L)-L.adjoint.comp (T.comp L)=L.adjoint.comp ((D-T).comp L) := by
    simp only [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub]
  rw [hid]
  calc
    _ ≤ ‖L.adjoint‖*‖(D-T).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L.adjoint‖*(‖D-T‖*‖L‖) := mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_comp_le _ _) L.adjoint.opNorm_nonneg
    _ = _ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring

def schurErrorConstant (g : ℝ) : ℝ :=
  12*(Real.sqrt 2*Interaction.mixedConstant*|g|)*(Real.sqrt 2*Interaction.LiebYamazaki.tailConstant*|g|) +
    36*(Real.sqrt 2*Interaction.mixedConstant*|g|)^2*Interaction.LiebYamazaki.tailConstant*|g|

theorem schurErrorConstant_nonneg (g : ℝ) : 0 ≤ schurErrorConstant g := by
  have hc := Interaction.mixedConstant_pos
  have hh := Interaction.LiebYamazaki.tailConstant_pos
  unfold schurErrorConstant
  positivity

variable (e : ℝ) (P0 P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def schurCorrection (Λ : Analysis.PositiveCutoff) :
    Energy.OneParticleSpace P0 →L[ℂ] Energy.OneParticleSpace P0 :=
  schurPullback (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P) (oneParticleChange P P0)
    (Cutoff.Inverse.schurCorrection e P he g hg hsmall Λ)

def singularSchurCorrection : Energy.OneParticleSpace P0 →L[ℂ] Energy.OneParticleSpace P0 :=
  schurPullback (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P) (oneParticleChange P P0)
    (Cutoff.Inverse.singularSchurCorrection e P he g hg hsmall)

theorem schurCorrection_spec (Λ : Analysis.PositiveCutoff) (f h : Energy.OneParticleSpace P0) :
    ⟪f,schurCorrection e P0 P he g hg hsmall Λ h⟫_ℂ =
      ⟪oneParticleChange P P0 f,
        Cutoff.Inverse.schurCorrection e P he g hg hsmall Λ (oneParticleChange P P0 h)⟫_ℂ := by
  unfold schurCorrection
  exact energyCorrectionPullback_pairing (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P) (oneParticleChange P P0)
    (Cutoff.Inverse.schurCorrection e P he g hg hsmall Λ) f h

theorem schurCorrection_norm_error (Λ : Analysis.PositiveCutoff) (hΛ : 1 ≤ Λ.val)
    (R : ℝ) (hR : 0 ≤ R) (hdist : ‖P-P0‖ ≤ R) :
    ‖schurCorrection e P0 P he g hg hsmall Λ-singularSchurCorrection e P0 P he g hg hsmall‖ ≤
      (4*(1+R^2)*schurErrorConstant g)/Real.sqrt Λ.val := by
  have h1 : ‖schurCorrection e P0 P he g hg hsmall Λ-
      singularSchurCorrection e P0 P he g hg hsmall‖ ≤
      ‖oneParticleChange P P0‖^2*
        ‖Cutoff.Inverse.schurCorrection e P he g hg hsmall Λ-Cutoff.Inverse.singularSchurCorrection e P he g hg hsmall‖ := by
    unfold schurCorrection singularSchurCorrection
    exact adjointPullback_error (E := Energy.OneParticleSpace P0) (H := Energy.OneParticleSpace P) (oneParticleChange P P0)
      (Cutoff.Inverse.schurCorrection e P he g hg hsmall Λ) (Cutoff.Inverse.singularSchurCorrection e P he g hg hsmall)
  have h2 := oneParticleChange_norm_sq P P0 R hR hdist
  have h3 := Cutoff.Inverse.schurCorrection_error e P he g hg hsmall Λ hΛ
  exact h1.trans ((mul_le_mul h2 h3 (ContinuousLinearMap.opNorm_nonneg _)
    (by positivity)).trans_eq (by unfold schurErrorConstant; ring))

include P0 in
theorem schurCorrection_uniform_on_ball (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun P : Fock.Momentum => schurCorrection e P0 P he g hg hsmall Λ)
      (fun P : Fock.Momentum => singularSchurCorrection e P0 P he g hg hsmall) atTop {P : Fock.Momentum | ‖P-P0‖ ≤ R} := by
  let : PseudoMetricSpace (Energy.OneParticleSpace P0 →L[ℂ] Energy.OneParticleSpace P0) :=
    ContinuousLinearMap.toPseudoMetricSpace
  have hi := (Real.continuous_sqrt.tendsto 0).comp
    ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp Interaction.positiveCutoff_coe_tendsto)
  change Tendsto (fun Λ : Analysis.PositiveCutoff => Real.sqrt (Λ.val⁻¹)) atTop (𝓝 (Real.sqrt (0 : ℝ))) at hi
  have hr : Tendsto (fun Λ : Analysis.PositiveCutoff => (4*(1+R^2)*schurErrorConstant g)/Real.sqrt Λ.val)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Real.sqrt_inv,Real.sqrt_zero,div_eq_mul_inv,mul_zero] using hi.const_mul (4*(1+R^2)*schurErrorConstant g)
  have hone : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, 1 ≤ Λ.val :=
    Interaction.positiveCutoff_coe_tendsto.eventually (eventually_ge_atTop 1)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have hrate := (tendsto_order.1 hr).2 eps heps
  filter_upwards [hone,hrate] with Λ hΛ hrateΛ
  intro P hP
  change ‖-singularSchurCorrection e P0 P he g hg hsmall+
    schurCorrection e P0 P he g hg hsmall Λ‖ < eps
  rw [add_comm,←sub_eq_add_neg]
  exact (schurCorrection_norm_error e P0 P he g hg hsmall Λ hΛ R hR hP).trans_lt hrateΛ

end WeakCoupling.Cutoff.Convergence
