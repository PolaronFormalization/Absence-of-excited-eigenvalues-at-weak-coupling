module

public import WeakCoupling.Feshbach.OneParticleColumns
public import WeakCoupling.Feshbach.BlockSolution

/-!
# Block Form

The true high-sector row of the full form in vacuum/one/high coordinates.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

def energyJoin (P : Fock.Momentum) (c : ℂ)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) : EnergySpace P :=
  c • Interaction.vacuumEnergyLift P + energyLift P f + (u : EnergySpace P)

theorem highOperator_physical_spec (g lam : ℝ) (P : Fock.Momentum)
    (w u : Hamiltonian.HighEnergySpace P 2) :
    ⟪w,highOperator g P lam u⟫_ℂ = (Hamiltonian.form g P none).form w u -
      (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (u : EnergySpace P)⟫_ℂ := by
  have h := highOperator_spec g P lam w u
  change ⟪w,highOperator g P lam u⟫_ℂ = (Hamiltonian.form g P none).form w u -
    (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (u : EnergySpace P)⟫_ℂ at h
  exact h

theorem blockForm_high_row (g lam : ℝ) (P : Fock.Momentum)
    (w : Hamiltonian.HighEnergySpace P 2) (c : ℂ) (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (w : EnergySpace P) (energyJoin P c f u) -
      (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (energyJoin P c f u)⟫_ℂ =
      ⟪w,coupling g P f + highOperator g P lam u⟫_ℂ := by
  have hm : ⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (energyLift P f)⟫_ℂ = 0 :=
    (inner_eq_zero_symm (𝕜 := ℂ)).mpr (high_physical_orthogonal P f w)
  rw [inner_add_right,highOperator_physical_spec]
  simp only [energyJoin,map_add,map_smulₛₗ,inner_add_right,inner_smul_right,
    Interaction.vacuumEnergyLift_embedding,form_high_two_vacuum,high_two_vacuum_physical_orthogonal,
    form_high_onePhonon,hm,smul_zero,mul_zero,zero_add,add_zero,RingHom.id_apply]
  ring

theorem blockForm_vacuum_row (g lam : ℝ) (P : Fock.Momentum)
    (c : ℂ) (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (energyJoin P c f u) -
      (lam : ℂ)*⟪Fock.vacuum,Energy.embedding P (energyJoin P c f u)⟫_ℂ =
      ((‖P‖^2-lam : ℝ) : ℂ)*c + sourceLinear g P f := by
  have hm : ⟪Fock.vacuum,Energy.embedding P (energyLift P f)⟫_ℂ = 0 :=
    (inner_eq_zero_symm (𝕜 := ℂ)).mpr (vacuum_physical_orthogonal P f)
  have hh : ⟪Fock.vacuum,Energy.embedding P (u : EnergySpace P)⟫_ℂ = 0 :=
    (inner_eq_zero_symm (𝕜 := ℂ)).mpr (high_two_vacuum_physical_orthogonal P u)
  simp only [energyJoin,map_add,map_smulₛₗ,inner_add_right,inner_smul_right,
    Interaction.vacuumEnergyLift_embedding,GroundState.vacuum_inner_self,GroundState.form_vacuum_diagonal,
    form_vacuum_high_two,form_vacuum_onePhonon,hm,hh,
    smul_eq_mul,RingHom.id_apply,Complex.ofReal_sub,Complex.ofReal_pow,mul_one,add_zero]
  ring

theorem blockForm_one_row (g lam : ℝ) (P : Fock.Momentum)
    (h : Energy.OneParticleSpace P) (c : ℂ) (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (energyLift P h) (energyJoin P c f u) -
      (lam : ℂ)*⟪Energy.embedding P (energyLift P h),Energy.embedding P (energyJoin P c f u)⟫_ℂ =
      ⟪h,(sourceLinear g P).adjoint c +
        (1-(lam : ℂ) • massOperator P) f + (coupling g P).adjoint u⟫_ℂ := by
  have hL : ⟪h,(sourceLinear g P).adjoint c⟫_ℂ = Energy.oneParticleSourceLoad g P h * c := by
    rw [(sourceLinear g P).adjoint_inner_right]
    simp [sourceLinear_apply,mul_comm]
  have hM : ⟪h,massOperator P f⟫_ℂ =
      ⟪Energy.oneParticleEmbedding P h,Energy.oneParticleEmbedding P f⟫_ℂ := by
    rw [massOperator,ContinuousLinearMap.comp_apply,
      (Energy.oneParticleEmbedding P).adjoint_inner_right]
  have hphys : ⟪Energy.embedding P (energyLift P h),Energy.embedding P (energyLift P f)⟫_ℂ =
      ⟪Energy.oneParticleEmbedding P h,Energy.oneParticleEmbedding P f⟫_ℂ := by
    rw [energyLift_physical,energyLift_physical,
      Fock.oneParticleInclusion_pairing,Fock.oneParticleExtraction_inclusion]
  rw [inner_add_right,inner_add_right,hL]
  simp only [energyJoin,map_add,map_smulₛₗ,inner_add_right,inner_smul_right,
    Interaction.vacuumEnergyLift_embedding,form_onePhonon_vacuum,form_onePhonon,
    form_onePhonon_high,vacuum_physical_orthogonal,
    high_physical_orthogonal,hphys,sub_apply,
    one_apply_eq_self,smul_apply,inner_sub_right,hM,
    RingHom.id_apply,smul_eq_mul,mul_zero,zero_add,add_zero]
  ring

/-- The three test sectors span the full original energy domain. -/
theorem blockForm_test_ext (g lam : ℝ) (P : Fock.Momentum) (u q : EnergySpace P)
    (hv : (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) u -
      (lam : ℂ)*⟪Fock.vacuum,Energy.embedding P u⟫_ℂ = ⟪Interaction.vacuumEnergyLift P,q⟫_ℂ)
    (h1 : ∀ f : Energy.OneParticleSpace P,
      (Hamiltonian.form g P none).form (energyLift P f) u -
        (lam : ℂ)*⟪Energy.embedding P (energyLift P f),Energy.embedding P u⟫_ℂ =
          ⟪energyLift P f,q⟫_ℂ)
    (h2 : ∀ w : Hamiltonian.HighEnergySpace P 2,
      (Hamiltonian.form g P none).form (w : EnergySpace P) u -
        (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P u⟫_ℂ =
          ⟪(w : EnergySpace P),q⟫_ℂ) :
    GroundState.vacuumEnergyOperator g P lam u = q := by
  apply ext_inner_left ℂ
  intro w
  rw [GroundState.vacuumEnergyOperator_spec]
  have hh1 := h1 (Energy.oneParticleProjection P w)
  have hh2 := h2 (Hamiltonian.highEnergyProject P 2 w)
  have hw := energy_vacuum_one_high_decomposition P w
  rw [← hw]
  simp only [map_add,map_smulₛₗ,inner_add_left,inner_smul_left,
    Interaction.vacuumEnergyLift_embedding,LinearMap.add_apply,LinearMap.smul_apply,
    RingHom.id_apply,smul_eq_mul]
  linear_combination (starRingEnd ℂ (GroundState.vacuumCoefficient (Energy.embedding P w))) * hv + hh1 + hh2

end WeakCoupling.Feshbach
