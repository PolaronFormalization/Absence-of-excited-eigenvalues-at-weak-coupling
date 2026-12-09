module

public import WeakCoupling.Feshbach.CrossSectors
public import WeakCoupling.GroundState.VacuumColumn

/-!
# Vacuum High

The vacuum is orthogonal to sectors with at least two phonons, and the singular form has
no direct coupling between these subspaces.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Feshbach

theorem high_two_vacuum_physical_orthogonal (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    ⟪Energy.embedding P (u : EnergySpace P),Fock.vacuum⟫_ℂ = 0 := by
  have hv := Fock.vacuumInclusion_pairing 1 (Energy.embedding P (u : EnergySpace P))
  rw [Fock.vacuumInclusion_one,highEnergy_low_coordinate P 2 0 (by omega) u] at hv
  have hz : ⟪Fock.vacuum,Energy.embedding P (u : EnergySpace P)⟫_ℂ = 0 :=
    hv.trans (inner_zero_right _)
  rw [← inner_conj_symm,hz,map_zero]

theorem form_high_two_vacuum (g : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (u : EnergySpace P) (Interaction.vacuumEnergyLift P) = 0 := by
  rw [GroundState.form_vacuum_column,high_two_vacuum_physical_orthogonal,
    sourceLoad_high_two,mul_zero,zero_add]

theorem form_vacuum_high_two (g : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (u : EnergySpace P) = 0 := by
  rw [(Hamiltonian.form g P none).hermitian,form_high_two_vacuum,star_zero]

end WeakCoupling.Feshbach
