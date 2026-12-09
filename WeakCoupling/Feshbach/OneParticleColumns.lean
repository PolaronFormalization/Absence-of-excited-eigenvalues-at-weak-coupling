module

public import WeakCoupling.Feshbach.VacuumHigh
public import WeakCoupling.Feshbach.SchurForm

/-!
# One Particle Columns

One-particle off-diagonal columns of the full singular form.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem vacuum_physical_orthogonal (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    ⟪Energy.embedding P (energyLift P f),Fock.vacuum⟫_ℂ = 0 := by
  rw [energyLift_physical,Fock.oneParticleInclusion_apply,lp.inner_single_left]
  rw [Fock.vacuum_succ,inner_zero_right]

theorem form_onePhonon_vacuum (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    (Hamiltonian.form g P none).form (energyLift P f) (Interaction.vacuumEnergyLift P) =
      Energy.oneParticleSourceLoad g P f := by
  rw [GroundState.form_vacuum_column,vacuum_physical_orthogonal,
    sourceLoad_onePhonon,mul_zero,zero_add]

theorem form_vacuum_onePhonon (g : ℝ) (P : Fock.Momentum) (f : Energy.OneParticleSpace P) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (energyLift P f) =
      sourceLinear g P f := by
  rw [(Hamiltonian.form g P none).hermitian,form_onePhonon_vacuum]
  rfl

theorem form_onePhonon_high (g : ℝ) (P : Fock.Momentum)
    (f : Energy.OneParticleSpace P) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (energyLift P f) (u : EnergySpace P) =
      ⟪f,(coupling g P).adjoint u⟫_ℂ := by
  rw [(Hamiltonian.form g P none).hermitian,form_high_onePhonon]
  simp only [Complex.star_def,inner_conj_symm]
  exact ((coupling g P).adjoint_inner_right f u).symm

end WeakCoupling.Feshbach
