module

public import WeakCoupling.GroundState.Completion
public import WeakCoupling.GroundState.VacuumDecomposition
public import WeakCoupling.Analysis.Spectral.Basic

/-!
# Eigenvector

A zero of the scalar Schur function yields a nonzero vector in the full singular
Hamiltonian domain, by the complete weak equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem schurVector_weak_equation (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg lam = 0)
    (w : EnergySpace P) :
    (Hamiltonian.form g P none).form w (schurVectorEnergy g P hg lam) =
      (lam : ℂ)*⟪Energy.embedding P w,
        Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ := by
  have hv := schurVector_vacuum_row g P hg lam
  rw [hroot,Complex.ofReal_zero] at hv
  have hv' := sub_eq_zero.mp hv
  have hh := sub_eq_zero.mp (schurVector_high_row g P hg lam (Hamiltonian.highEnergyProject P 1 w))
  have hd := energy_vacuum_high_decomposition P w
  rw [← hd]
  simp only [map_add,map_smulₛₗ,inner_add_left,inner_smul_left,Interaction.vacuumEnergyLift_embedding]
  change (starRingEnd ℂ) (vacuumCoefficient (Energy.embedding P w)) *
      (Hamiltonian.form g P none).form (Interaction.vacuumEnergyLift P) (schurVectorEnergy g P hg lam) +
      (Hamiltonian.form g P none).form (Hamiltonian.highEnergyProject P 1 w : EnergySpace P)
        (schurVectorEnergy g P hg lam) =
      (lam : ℂ)*((starRingEnd ℂ) (vacuumCoefficient (Energy.embedding P w)) *
        ⟪Fock.vacuum,Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ +
        ⟪Energy.embedding P (Hamiltonian.highEnergyProject P 1 w : EnergySpace P),
          Energy.embedding P (schurVectorEnergy g P hg lam)⟫_ℂ)
  rw [hv',hh]
  ring

theorem schurVector_eigenvector (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg lam = 0) :
    LinearPMap.HasEigenvalue (hamiltonian g P) lam := by
  obtain ⟨hm,he⟩ := Hamiltonian.domain_of_equation g P
    (schurVectorEnergy g P hg lam)
    ((lam : ℂ) • Energy.embedding P (schurVectorEnergy g P hg lam)) (by
      intro w
      rw [inner_smul_right]
      exact schurVector_weak_equation g P hg lam hroot w)
  exact ⟨⟨Energy.embedding P (schurVectorEnergy g P hg lam),hm⟩,
    schurVector_embedding_ne_zero g P hg lam,he⟩

end WeakCoupling.GroundState
