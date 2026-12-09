module

public import WeakCoupling.GroundState.Block
public import WeakCoupling.GroundState.VacuumScalar

/-!
# Block Form

The full singular form in the bounded scalar/nonvacuum coordinates. Every test vector
remains in the complete energy domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem nonvacuumOperator_physical_spec (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (w u : Hamiltonian.HighEnergySpace P 1) :
    ⟪w,nonvacuumOperator g P lam u⟫_ℂ = (Hamiltonian.form g P none).form w u -
      (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (u : EnergySpace P)⟫_ℂ := by
  have h := nonvacuumOperator_spec g P lam w u
  have hi : ⟪Hamiltonian.highEnergyEmbedding P 1 w,Hamiltonian.highEnergyEmbedding P 1 u⟫_ℂ =
      ⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (u : EnergySpace P)⟫_ℂ := by
    change ⟪(Hamiltonian.highEnergyEmbedding P 1 w : Fock.Space),
      (Hamiltonian.highEnergyEmbedding P 1 u : Fock.Space)⟫_ℂ = _
    rw [Hamiltonian.highEnergyEmbedding_apply,Hamiltonian.highEnergyEmbedding_apply]
  rw [hi] at h
  exact h

theorem blockForm_high_row (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (w : Hamiltonian.HighEnergySpace P 1) (z : ℂ × Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.form g P none).form (w : EnergySpace P) (energyJoin P z) -
      (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),Energy.embedding P (energyJoin P z)⟫_ℂ =
      ⟪w,sourceInclusion g P z.1 + nonvacuumOperator g P lam z.2⟫_ℂ := by
  rw [inner_add_right,nonvacuumOperator_physical_spec]
  simp only [energyJoin_apply,map_add,map_smulₛₗ,inner_add_right,inner_smul_right,
    Interaction.vacuumEnergyLift_embedding,highEnergyEmbedding_vacuum_orthogonal,form_high_vacuum_column,
    sourceInclusion,ContinuousLinearMap.toSpanSingleton_apply,RingHom.id_apply]
  rw [Analysis.Forms.loadRiesz_spec]
  ring

theorem blockForm_vacuum_row (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (z : ℂ × Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (energyJoin P z) -
      (lam : ℂ)*⟪Fock.vacuum,Energy.embedding P (energyJoin P z)⟫_ℂ =
      vacuumBlock P lam z.1 + sourcePairing g P z.2 := by
  have hvh : (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (z.2 : EnergySpace P) =
      sourcePairing g P z.2 := by
    rw [(Hamiltonian.form g P none).hermitian,form_high_vacuum_column,Analysis.Forms.loadRiesz_spec]
    exact (inner_conj_symm (𝕜 := ℂ) (Analysis.Forms.loadRiesz (Symmetry.highFiberSourceLoad g P 1)) z.2)
  have hv0 : ⟪Fock.vacuum,Energy.embedding P (z.2 : EnergySpace P)⟫_ℂ = 0 :=
    (inner_eq_zero_symm (𝕜 := ℂ)).mpr (highEnergyEmbedding_vacuum_orthogonal P z.2)
  simp only [energyJoin_apply,map_add,map_smulₛₗ,inner_add_right,inner_smul_right,
    Interaction.vacuumEnergyLift_embedding,vacuum_inner_self,hv0,hvh,form_vacuum_diagonal,
    vacuumBlock,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_pow,RingHom.id_apply]
  ring

theorem blockForm_identity (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (w z : ℂ × Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.form g P none).form (energyJoin P w) (energyJoin P z) -
      (lam : ℂ)*⟪Energy.embedding P (energyJoin P w),Energy.embedding P (energyJoin P z)⟫_ℂ =
      ⟪w.1,(blockOperator g P lam z).1⟫_ℂ +
        ⟪w.2,(blockOperator g P lam z).2⟫_ℂ := by
  have hv := blockForm_vacuum_row g P lam z
  have hh := blockForm_high_row g P lam w.2 z
  rw [energyJoin_apply]
  simp only [map_add,map_smulₛₗ,inner_add_left,inner_smul_left,Interaction.vacuumEnergyLift_embedding,
    blockOperator,MathPhys.Block.operator_apply,RCLike.inner_apply']
  change (starRingEnd ℂ) w.1 * (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P)
      (energyJoin P z) + (Hamiltonian.form g P none).form (w.2 : EnergySpace P)
      (energyJoin P z) - (lam : ℂ)*((starRingEnd ℂ) w.1 *
        ⟪Fock.vacuum,Energy.embedding P (energyJoin P z)⟫_ℂ +
        ⟪Energy.embedding P (w.2 : EnergySpace P),Energy.embedding P (energyJoin P z)⟫_ℂ) =
      (starRingEnd ℂ) w.1 * (vacuumBlock P lam z.1 + sourcePairing g P z.2) +
        ⟪w.2,sourceInclusion g P z.1 + nonvacuumOperator g P lam z.2⟫_ℂ
  linear_combination (starRingEnd ℂ w.1) * hv + hh

end WeakCoupling.GroundState
