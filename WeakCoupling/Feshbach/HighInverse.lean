module

public import WeakCoupling.GroundState.Inverse

/-!
# High Inverse

The form compressed to sectors with at least two phonons has a coercive representative.
Its inverse in the energy norm has norm at most eight.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def highBase (g : ℝ) (P : Fock.Momentum) : Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  MathPhys.CoerciveForm.riesz (Hamiltonian.compressedForm g P 2 none) -
    ((Hamiltonian.compressedForm g P 2 none).shift : ℂ) •
      ((Hamiltonian.highEnergyEmbedding P 2).adjoint.comp (Hamiltonian.highEnergyEmbedding P 2))

def highOperator (g : ℝ) (P : Fock.Momentum) (lam : ℝ) : Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  Analysis.Forms.sourceOperator (highBase g P) (Hamiltonian.highEnergyEmbedding P 2) lam

theorem highBase_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) :
    (highBase g P).adjoint = highBase g P := by
  simp only [highBase,map_sub,map_smulₛₗ,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,Complex.conj_ofReal,(MathPhys.CoerciveForm.riesz_spec _).2.1]

theorem highOperator_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) (lam : ℝ) :
    (highOperator g P lam).adjoint = highOperator g P lam :=
  Analysis.Forms.sourceOperator_isSelfAdjoint _ _ (highBase_isSelfAdjoint g P) lam

theorem highOperator_spec (g : ℝ) (P : Fock.Momentum) (lam : ℝ) (w u : Hamiltonian.HighEnergySpace P 2) :
    ⟪w,highOperator g P lam u⟫_ℂ = (Hamiltonian.compressedForm g P 2 none).form w u -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P 2 w,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ := by
  simp only [highOperator,Analysis.Forms.sourceOperator,highBase,sub_apply,
    smul_apply,ContinuousLinearMap.comp_apply,inner_sub_right,inner_smul_right]
  rw [← (MathPhys.CoerciveForm.riesz_spec (Hamiltonian.compressedForm g P 2 none)).1]
  simp only [(Hamiltonian.highEnergyEmbedding P 2).adjoint_inner_right]
  rw [MathPhys.CoerciveForm.shifted_apply]
  have he : (Hamiltonian.compressedForm g P 2 none).embedding = Hamiltonian.highEnergyEmbedding P 2 := rfl
  rw [he]
  ring

def highCoercivity (g e eps : ℝ) (P : Fock.Momentum)
    (hg : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    Symmetry.CompressedCoercivity g (e+1-eps) P 2 none where
  operator := highOperator g P (e+1-eps)
  selfadjoint := highOperator_isSelfAdjoint g P (e+1-eps)
  lower := 1/8
  positive := by norm_num
  representative := highOperator_spec g P (e+1-eps)
  bound u := by
    have h := Interaction.Sectors.fiberForm_twoSector_energy_lower g e eps P u hg heLower he heps hsmall
    have hi : (⟪Hamiltonian.highEnergyEmbedding P 2 u,Hamiltonian.highEnergyEmbedding P 2 u⟫_ℂ).re =
        ‖Energy.embedding P (u : EnergySpace P)‖^2 := by
      change (⟪(Hamiltonian.highEnergyEmbedding P 2 u : Fock.Space),
        (Hamiltonian.highEnergyEmbedding P 2 u : Fock.Space)⟫_ℂ).re = _
      simp only [Hamiltonian.highEnergyEmbedding_apply]
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P (u : EnergySpace P))).symm
    rw [highOperator_spec,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hi]
    exact h

def highInverse (g e eps : ℝ) (P : Fock.Momentum)
    (hg : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    Hamiltonian.HighEnergySpace P 2 →L[ℂ] Hamiltonian.HighEnergySpace P 2 :=
  let d := highCoercivity g e eps P hg heLower he heps hsmall
  Analysis.Forms.coerciveEnergyInverse d.operator d.selfadjoint d.positive d.bound

theorem highInverse_norm_le (g e eps : ℝ) (P : Fock.Momentum)
    (hg : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    ‖highInverse g e eps P hg heLower he heps hsmall‖ ≤ 8 := by
  let d := highCoercivity g e eps P hg heLower he heps hsmall
  have h := Analysis.Forms.coerciveEnergyInverse_norm_le d.operator d.selfadjoint d.positive d.bound
  change ‖highInverse g e eps P hg heLower he heps hsmall‖ ≤ (1/8 : ℝ)⁻¹ at h
  norm_num at h
  exact h

end WeakCoupling.Feshbach
