module

public import WeakCoupling.GroundState.SchurVector

/-!
# Completion

The exact scalar Schur completion evaluated on its form-domain vector.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem schurVector_vacuum_row (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (schurVectorEnergy g P hg lam) -
      (lam : ℂ)*⟪Fock.vacuum,Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ =
      (schurFunction g P hg lam : ℂ) := by
  have hvh : (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P)
      (sourceSolution g P lam hg lam.property : EnergySpace P) =
      (vacuumSelfEnergy g P hg lam : ℂ) := by
    rw [(Hamiltonian.form g P none).hermitian,form_high_vacuum_column,
      sourceSolution_sourceValue]
    exact Complex.conj_ofReal _
  have hc : ⟪Fock.vacuum,Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ = 1 := by
    rw [← inner_conj_symm (𝕜 := ℂ) Fock.vacuum
      (Energy.embedding P (schurVectorEnergy g P hg lam)),
      schurVector_vacuum_coefficient,map_one]
  rw [hc,schurVectorEnergy,map_sub,form_vacuum_diagonal,hvh,mul_one]
  simp only [schurFunction,Complex.ofReal_sub,Complex.ofReal_pow]
  ring

theorem schurVector_completion (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    (Hamiltonian.form g P none).form (schurVectorEnergy g P hg lam)
      (schurVectorEnergy g P hg lam) -
      (lam : ℂ)*⟪Energy.embedding P (schurVectorEnergy g P hg lam),
        Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ =
      (schurFunction g P hg lam : ℂ) := by
  have hv := schurVector_vacuum_row g P hg lam
  have hh := schurVector_high_row g P hg lam
    (sourceSolution g P lam hg lam.property)
  have he : Energy.embedding P (schurVectorEnergy g P hg lam) =
      Fock.vacuum - Energy.embedding P
        (sourceSolution g P lam hg lam.property : EnergySpace P) := by
    rw [schurVectorEnergy,map_sub,Interaction.vacuumEnergyLift_embedding]
  have hf : (Hamiltonian.form g P none).form (schurVectorEnergy g P hg lam)
      (schurVectorEnergy g P hg lam) =
      (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (schurVectorEnergy g P hg lam) -
      (Hamiltonian.form g P none).form
        (sourceSolution g P lam hg lam.property : EnergySpace P)
        (schurVectorEnergy g P hg lam) := by
    change (Hamiltonian.form g P none).form
      (Interaction.vacuumEnergyLift P - (sourceSolution g P lam hg lam.property : EnergySpace P))
      (schurVectorEnergy g P hg lam) = _
    rw [map_sub]
    rfl
  have hi : ⟪Energy.embedding P (schurVectorEnergy g P hg lam),
      Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ =
      ⟪Fock.vacuum,Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ -
      ⟪Energy.embedding P (sourceSolution g P lam hg lam.property : EnergySpace P),
        Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ := by
    nth_rw 1 [he]
    exact inner_sub_left _ _ _
  rw [hf,hi]
  rw [← hv]
  linear_combination -hh

end WeakCoupling.GroundState
