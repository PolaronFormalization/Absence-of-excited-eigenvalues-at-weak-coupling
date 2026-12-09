module

public import WeakCoupling.Feshbach.HighInverse

/-!
# Physical Inverse

The high-sector inverse satisfies the weak equation and has physical operator norm at
most four.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

variable (g e eps : ℝ) (P : Fock.Momentum)
    (hg : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)

theorem highInverse_right_apply (u : Hamiltonian.HighEnergySpace P 2) :
    highOperator g P (e+1-eps)
      (highInverse g e eps P hg heLower he heps hsmall u) = u := by
  let d := highCoercivity g e eps P hg heLower he heps hsmall
  exact congrArg (fun T : Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 => T u)
    (Analysis.Forms.coerciveEnergyInverse_right d.operator d.selfadjoint d.positive d.bound)

theorem highInverse_left_apply (u : Hamiltonian.HighEnergySpace P 2) :
    highInverse g e eps P hg heLower he heps hsmall
      (highOperator g P (e+1-eps) u) = u := by
  let d := highCoercivity g e eps P hg heLower he heps hsmall
  exact congrArg (fun T : Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 => T u)
    (Analysis.Forms.coerciveEnergyInverse_left d.operator d.selfadjoint d.positive d.bound)

def highResolvent : Hamiltonian.HighSectorSpace 2 →L[ℂ] Hamiltonian.HighSectorSpace 2 :=
  (Hamiltonian.highEnergyEmbedding P 2).comp
    ((highInverse g e eps P hg heLower he heps hsmall).comp
      (Hamiltonian.highEnergyEmbedding P 2).adjoint)

theorem highResolvent_weak (f : Hamiltonian.HighSectorSpace 2) (w : Hamiltonian.HighEnergySpace P 2) :
    let u := highInverse g e eps P hg heLower he heps hsmall
      ((Hamiltonian.highEnergyEmbedding P 2).adjoint f)
    (Hamiltonian.compressedForm g P 2 none).form w u -
      ((e+1-eps : ℝ) : ℂ)*⟪Hamiltonian.highEnergyEmbedding P 2 w,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ =
      ⟪Hamiltonian.highEnergyEmbedding P 2 w,f⟫_ℂ := by
  dsimp only
  rw [← highOperator_spec,highInverse_right_apply]
  exact (Hamiltonian.highEnergyEmbedding P 2).adjoint_inner_right w f

theorem highResolvent_norm_le :
    ‖highResolvent g e eps P hg heLower he heps hsmall‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  let u := highInverse g e eps P hg heLower he heps hsmall
    ((Hamiltonian.highEnergyEmbedding P 2).adjoint f)
  have hm := Interaction.Sectors.fiberForm_twoSector_mass_lower g e eps P u hg heLower he heps hsmall
  have hi : (⟪Hamiltonian.highEnergyEmbedding P 2 u,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ).re =
      ‖Energy.embedding P (u : EnergySpace P)‖^2 := by
    change (⟪(Hamiltonian.highEnergyEmbedding P 2 u : Fock.Space),
      (Hamiltonian.highEnergyEmbedding P 2 u : Fock.Space)⟫_ℂ).re = _
    simp only [Hamiltonian.highEnergyEmbedding_apply]
    simpa only [RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P (u : EnergySpace P))).symm
  have hw := congrArg Complex.re
    (highResolvent_weak g e eps P hg heLower he heps hsmall f u)
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hw
  change ((Hamiltonian.form g P none).form (u : EnergySpace P) (u : EnergySpace P)).re -
    (e+1-eps)*(⟪Hamiltonian.highEnergyEmbedding P 2 u,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ).re =
      (⟪Hamiltonian.highEnergyEmbedding P 2 u,f⟫_ℂ).re at hw
  rw [hi] at hw
  have hcs := (Complex.re_le_norm (⟪Hamiltonian.highEnergyEmbedding P 2 u,f⟫_ℂ)).trans
    (norm_inner_le_norm (𝕜 := ℂ) (Hamiltonian.highEnergyEmbedding P 2 u) f)
  have hn : ‖Hamiltonian.highEnergyEmbedding P 2 u‖ = ‖Energy.embedding P (u : EnergySpace P)‖ := rfl
  rw [hn] at hcs
  change ‖Energy.embedding P (u : EnergySpace P)‖ ≤ 4*‖f‖
  by_cases hz : ‖Energy.embedding P (u : EnergySpace P)‖ = 0
  · rw [hz]
    positivity
  · have hp := lt_of_le_of_ne (norm_nonneg (Energy.embedding P (u : EnergySpace P))) (Ne.symm hz)
    nlinarith

end WeakCoupling.Feshbach
