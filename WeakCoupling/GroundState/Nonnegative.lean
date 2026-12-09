module

public import WeakCoupling.GroundState.Eigenvector

/-!
# Nonnegative

Schur completion at a scalar root makes the full shifted form nonnegative, using the
nonvacuum coercivity.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem form_nonnegative_at_vacuum_root (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (lam : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg lam = 0)
    (w : EnergySpace P) :
    (lam : ℝ)*‖Energy.embedding P w‖^2 ≤ ((Hamiltonian.form g P none).form w w).re := by
  let s := Analysis.shiftedForm (Hamiltonian.form g P none).form (Energy.embedding P) (-(lam : ℝ))
  let psi := schurVectorEnergy g P hg lam
  have hs : ∀ v u, s v u = star (s u v) :=
    Analysis.shiftedForm_hermitian _ _ _ (Hamiltonian.form g P none).hermitian
  have hker : ∀ u, s u psi = 0 := by
    intro u
    rw [Analysis.shiftedForm_apply,schurVector_weak_equation g P hg lam hroot,
      Complex.ofReal_neg]
    ring
  have hleft : ∀ u, s psi u = 0 := by
    intro u
    simpa only [hker,star_zero] using hs psi u
  let c : ℂ := vacuumCoefficient (Energy.embedding P w)
  let y : Hamiltonian.HighEnergySpace P 1 := Hamiltonian.highEnergyProject P 1 w + c • sourceSolution g P lam hg lam.property
  have hd : c • psi + (y : EnergySpace P) = w := by
    have hw := energy_vacuum_high_decomposition P w
    change c • (Interaction.vacuumEnergyLift P -
      (sourceSolution g P lam hg lam.property : EnergySpace P)) +
      ((Hamiltonian.highEnergyProject P 1 w : EnergySpace P) +
        c • (sourceSolution g P lam hg lam.property : EnergySpace P)) = w
    change c • Interaction.vacuumEnergyLift P + (Hamiltonian.highEnergyProject P 1 w : EnergySpace P) = w at hw
    rw [smul_sub]
    calc
      _ = c • Interaction.vacuumEnergyLift P + (Hamiltonian.highEnergyProject P 1 w : EnergySpace P) := by module
      _ = w := hw
  have hshift : s w w = s (y : EnergySpace P) (y : EnergySpace P) := by
    calc
      _ = s (c • psi + (y : EnergySpace P)) (c • psi + (y : EnergySpace P)) := by rw [hd]
      _ = _ := by
        simp only [map_add,map_smulₛₗ,LinearMap.add_apply,LinearMap.smul_apply,
          hker,hleft,zero_add,add_zero,smul_zero]
  have hinner (u : EnergySpace P) : (⟪Energy.embedding P u,Energy.embedding P u⟫_ℂ).re =
      ‖Energy.embedding P u‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P u)).symm
  have hpos : 0 ≤ (s (y : EnergySpace P) (y : EnergySpace P)).re := by
    have hb := Interaction.Sectors.fiberForm_nonvacuum_coercive g lam P y hg lam.property
    have hl := Interaction.Sectors.nonvacuum_coercivity_positive g lam hg lam.property
    rw [Analysis.shiftedForm_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hinner]
    nlinarith [sq_nonneg ‖y‖]
  rw [← hshift] at hpos
  rw [Analysis.shiftedForm_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hinner] at hpos
  linarith

end WeakCoupling.GroundState
