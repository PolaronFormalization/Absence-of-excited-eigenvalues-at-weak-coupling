module

public import WeakCoupling.Interaction.Sectors.Nonvacuum

/-!
# Two Sector

The two-sector lower bounds, with exactly C₂=4C_L and the separate smallness condition
C₂|g|²≤1/8.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Sectors

theorem fiberForm_quarter_lower (g e eps : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (hg : |g| ≤ 1/4) (he : e ≤ 0) (heps : 0 ≤ eps) :
    (3/4 : ℝ)*Energy.freeEnergy P (Energy.embedding P u) -
      (1+sectorQuadraticConstant*|g|^2)*‖Energy.embedding P u‖^2 ≤
        ((Hamiltonian.form g P none).form u u).re - (e+1-eps)*‖Energy.embedding P u‖^2 := by
  have hb := Interaction.singular_liebYamazaki_small g P u (1/4 : ℝ) (by norm_num) (by norm_num) hg
  have hl := neg_le_of_abs_le ((Complex.abs_re_le_norm (Interaction.form g P u u)).trans hb)
  have he' := mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg ‖Energy.embedding P u‖)
  have heps' := mul_nonneg heps (sq_nonneg ‖Energy.embedding P u‖)
  rw [Hamiltonian.form_singular_apply,Complex.add_re,Energy.Domains.freeForm_physical_energy]
  dsimp only [sectorQuadraticConstant]
  rw [sq_abs]
  nlinarith

theorem fiberForm_twoSector_energy_lower (g e eps : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2)
    (hg : |g| ≤ 1/4) (_heLower : -sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    (1/8 : ℝ)*‖u‖^2 ≤
      ((Hamiltonian.form g P none).form u u).re - (e+1-eps)*‖Energy.embedding P (u : EnergySpace P)‖^2 := by
  have hb := fiberForm_quarter_lower g e eps P (u : EnergySpace P) hg he heps
  have hN := highEnergy_number_lower P 2 u
  have hk := Interaction.Bounds.energyKineticNorm_number_identity P (u : EnergySpace P)
  change Interaction.Bounds.energyKineticNorm P u ^ 2 + energyNumberExpectation P u = _ at hk
  have hn : ‖u‖^2 = ‖Energy.embedding P (u : EnergySpace P)‖^2 +
      Energy.freeEnergy P (Energy.embedding P (u : EnergySpace P)) :=
    Energy.embedding_norm_identity P (u : EnergySpace P)
  have hm := mul_nonneg (show 0 ≤ (1/8 : ℝ)-sectorQuadraticConstant*|g|^2 by linarith)
    (sq_nonneg ‖Energy.embedding P (u : EnergySpace P)‖)
  norm_num only [Nat.cast_ofNat] at hN
  nlinarith [sq_nonneg (Interaction.Bounds.energyKineticNorm P (u : EnergySpace P))]

theorem fiberForm_twoSector_mass_lower (g e eps : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 2)
    (hg : |g| ≤ 1/4) (_heLower : -sectorEnergyConstant*|g|^2 ≤ e)
    (he : e ≤ 0) (heps : 0 ≤ eps) (hsmall : sectorQuadraticConstant*|g|^2 ≤ 1/8) :
    (1/4 : ℝ)*‖Energy.embedding P (u : EnergySpace P)‖^2 ≤
      ((Hamiltonian.form g P none).form u u).re - (e+1-eps)*‖Energy.embedding P (u : EnergySpace P)‖^2 := by
  have hb := fiberForm_quarter_lower g e eps P (u : EnergySpace P) hg he heps
  have hN := highEnergy_number_lower P 2 u
  have hk := Interaction.Bounds.energyKineticNorm_number_identity P (u : EnergySpace P)
  change Interaction.Bounds.energyKineticNorm P u ^ 2 + energyNumberExpectation P u = _ at hk
  have hm := mul_nonneg (show 0 ≤ (1/8 : ℝ)-sectorQuadraticConstant*|g|^2 by linarith)
    (sq_nonneg ‖Energy.embedding P (u : EnergySpace P)‖)
  norm_num only [Nat.cast_ofNat] at hN
  nlinarith [sq_nonneg (Interaction.Bounds.energyKineticNorm P (u : EnergySpace P)),
    sq_nonneg ‖Energy.embedding P (u : EnergySpace P)‖]

end WeakCoupling.Interaction.Sectors
