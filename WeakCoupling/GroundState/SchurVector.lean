module

public import WeakCoupling.GroundState.VacuumScalar

/-!
# Schur Vector

The vacuum Schur vector in the form domain: its nonvacuum weak row vanishes, and its
vacuum coefficient is one.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

def schurVectorEnergy (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) : EnergySpace P :=
  Interaction.vacuumEnergyLift P - (sourceSolution g P lam hg lam.property : EnergySpace P)

theorem schurVector_high_row (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (w : Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.form g P none).form (w : EnergySpace P) (schurVectorEnergy g P hg lam) -
      (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),
        Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ = 0 := by
  have hw := sourceSolution_equation g P lam hg lam.property w
  have hi : ⟪Hamiltonian.highEnergyEmbedding P 1 w,
      Hamiltonian.highEnergyEmbedding P 1 (sourceSolution g P lam hg lam.property)⟫_ℂ =
      ⟪Energy.embedding P (w : EnergySpace P),
        Energy.embedding P (sourceSolution g P lam hg lam.property : EnergySpace P)⟫_ℂ := by
    change ⟪(Hamiltonian.highEnergyEmbedding P 1 w : Fock.Space),
      (Hamiltonian.highEnergyEmbedding P 1 (sourceSolution g P lam hg lam.property) : Fock.Space)⟫_ℂ = _
    rw [Hamiltonian.highEnergyEmbedding_apply,Hamiltonian.highEnergyEmbedding_apply]
  rw [hi] at hw
  change (Hamiltonian.form g P none).form (w : EnergySpace P)
      (sourceSolution g P lam hg lam.property : EnergySpace P) -
    (lam : ℂ)*⟪Energy.embedding P (w : EnergySpace P),
      Energy.embedding P (sourceSolution g P lam hg lam.property : EnergySpace P)⟫_ℂ =
    Symmetry.highFiberSourceLoad g P 1 w at hw
  simp only [schurVectorEnergy,map_sub,inner_sub_right,
    Interaction.vacuumEnergyLift_embedding,form_high_vacuum_column,highEnergyEmbedding_vacuum_orthogonal]
  rw [← hw]
  ring

theorem schurVector_vacuum_coefficient (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    ⟪Energy.embedding P (schurVectorEnergy g P hg lam),Fock.vacuum⟫_ℂ = 1 := by
  rw [schurVectorEnergy,map_sub,inner_sub_left,Interaction.vacuumEnergyLift_embedding,
    vacuum_inner_self,highEnergyEmbedding_vacuum_orthogonal,sub_zero]

theorem schurVector_embedding_ne_zero (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    Energy.embedding P (schurVectorEnergy g P hg lam) ≠ 0 := by
  intro hz
  have h := schurVector_vacuum_coefficient g P hg lam
  rw [hz,inner_zero_left] at h
  exact zero_ne_one h

end WeakCoupling.GroundState
