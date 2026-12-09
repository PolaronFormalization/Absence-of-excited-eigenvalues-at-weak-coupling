module

public import WeakCoupling.GroundState.Smallness
public import WeakCoupling.GroundState.Spectral

/-!
# Ground State — Construction

The scalar vacuum Schur function has a unique root below the nonvacuum threshold. The
root is the ground energy and yields a nonzero eigenvector in the full Hamiltonian
domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem schurVector_embedding (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) :
    Energy.embedding P (schurVectorEnergy g P hg lam) = Fock.vacuum -
      Energy.embedding P (sourceSolution g P lam hg lam.property : EnergySpace P) := by
  rw [schurVectorEnergy,map_sub,Interaction.vacuumEnergyLift_embedding]

theorem schurVector_mem_domain (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg lam = 0) :
    ∃ hm : Energy.embedding P (schurVectorEnergy g P hg lam) ∈ (hamiltonian g P).domain,
      hamiltonian g P ⟨Energy.embedding P (schurVectorEnergy g P hg lam),hm⟩ =
        (lam : ℂ) • Energy.embedding P (schurVectorEnergy g P hg lam) := by
  apply Hamiltonian.domain_of_equation g P (schurVectorEnergy g P hg lam)
  intro w
  rw [inner_smul_right]
  exact schurVector_weak_equation g P hg lam hroot w

theorem ground_state : ∃ s : ℝ, 0 < s ∧ ∀ (g : ℝ), |g| < s → ∀ (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
    ∃ hg : |g| ≤ 1/4, ∃ he : LinearPMap.groundEnergy (hamiltonian g P) < Interaction.Sectors.nonvacuumThreshold g,
      -1 < LinearPMap.groundEnergy (hamiltonian g P) ∧
      LinearPMap.groundEnergy (hamiltonian g P) ≤ ‖P‖^2 ∧
      -(Interaction.Sectors.sectorEnergyConstant*|g|^2) ≤ LinearPMap.groundEnergy (hamiltonian g P) ∧
      schurFunction g P hg ⟨LinearPMap.groundEnergy (hamiltonian g P),he⟩ = 0 ∧
      (∀ a, schurFunction g P hg a = 0 → (a : ℝ) = LinearPMap.groundEnergy (hamiltonian g P)) ∧
      LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (Interaction.Sectors.nonvacuumThreshold g) =
        {LinearPMap.groundEnergy (hamiltonian g P)} ∧
      (∀ w : EnergySpace P, LinearPMap.groundEnergy (hamiltonian g P)*‖Energy.embedding P w‖^2 ≤
        ((Hamiltonian.form g P none).form w w).re) ∧
      let lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g) := ⟨LinearPMap.groundEnergy (hamiltonian g P),he⟩
      let psi := Energy.embedding P (schurVectorEnergy g P hg lam)
      psi = Fock.vacuum - Energy.embedding P
        (sourceSolution g P lam hg lam.property : EnergySpace P) ∧
      ⟪psi,Fock.vacuum⟫_ℂ = 1 ∧ psi ≠ 0 ∧
      ∃ hm : psi ∈ (hamiltonian g P).domain,
        hamiltonian g P ⟨psi,hm⟩ = (LinearPMap.groundEnergy (hamiltonian g P) : ℂ) • psi := by
  obtain ⟨s,hs,hsmall⟩ := root_uniform_smallness
  refine ⟨s,hs,?_⟩
  intro g hg P hP
  obtain ⟨hgc,hL,hquad⟩ := hsmall g hg
  have hminus : -1 < Interaction.Sectors.nonvacuumThreshold g := by linarith
  have hPsq : ‖P‖^2 < Interaction.Sectors.nonvacuumThreshold g := by nlinarith [norm_nonneg P]
  obtain ⟨e,hel,heu,hroot,hunique⟩ := schurFunction_existsUnique_root g P hgc
    hminus hPsq (hquad.trans (by norm_num))
  have hE := root_groundEnergy g P hgc e hroot
  have he : LinearPMap.groundEnergy (hamiltonian g P) < Interaction.Sectors.nonvacuumThreshold g := by
    rw [hE]
    exact e.property
  let lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g) := ⟨LinearPMap.groundEnergy (hamiltonian g P),he⟩
  have heq : lam = e := Subtype.ext hE
  have hr : schurFunction g P hgc lam = 0 := by rw [heq]; exact hroot
  refine ⟨hgc,he,?_,?_,?_,hr,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hE] using hel
  · simpa only [hE] using heu
  · simpa only [hE] using root_energy_lower g P hgc e hroot
  · intro a ha
    exact (congrArg Subtype.val (hunique a ha)).trans hE.symm
  · simpa only [hE] using root_spectrum_below g P hgc e hroot
  · exact form_nonnegative_at_vacuum_root g P hgc lam hr
  · exact schurVector_embedding g P hgc lam
  · exact schurVector_vacuum_coefficient g P hgc lam
  · exact schurVector_embedding_ne_zero g P hgc lam
  · exact schurVector_mem_domain g P hgc lam hr

end WeakCoupling.GroundState
