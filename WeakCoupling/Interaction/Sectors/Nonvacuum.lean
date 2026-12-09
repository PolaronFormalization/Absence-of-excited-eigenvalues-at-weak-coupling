module

public import WeakCoupling.Interaction.Sectors.Bounds
public import WeakCoupling.Interaction.Bounds.EnergyIdentity
public import WeakCoupling.Hamiltonian.Sectors

/-!
# Nonvacuum

High-sector number lower bounds and the nonvacuum coercivity.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Sectors

def energyNumberExpectation (P : Fock.Momentum) (u : EnergySpace P) : ℝ :=
  ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
    (Fock.numberFormRootInput (Energy.numberCoordinates P u))‖^2

theorem highEnergy_number_lower (P : Fock.Momentum) (m : ℕ) (u : Hamiltonian.HighEnergySpace P m) :
    (m : ℝ)*‖Energy.embedding P (u : EnergySpace P)‖^2 ≤ energyNumberExpectation P u := by
  let v := Energy.embedding P (u : EnergySpace P)
  have hv : Fock.highSectorProjection m v = v := by
    rw [← Energy.highProjection_intertwines]
    exact congrArg (Energy.embedding P) ((Hamiltonian.highEnergy_mem_iff P m (u : EnergySpace P)).mp u.property)
  have hs := (Analysis.memℓp_two_iff_sq _).mp v.property
  have hN := Fock.numberFormRoot_summable (Energy.numberCoordinates P (u : EnergySpace P))
  rw [Energy.numberCoordinates_intertwines] at hN
  change (m : ℝ)*‖v‖^2 ≤ _
  rw [Fock.norm_sq_eq_tsum]
  change (m : ℝ)*(∑' n : ℕ, ‖v n‖^2) ≤
    ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2)
      (Fock.numberFormRootInput (Energy.numberCoordinates P (u : EnergySpace P)))‖^2
  rw [Fock.numberFormRoot_norm,Energy.numberCoordinates_intertwines]
  have hterms : ∀ n : ℕ, (m : ℝ)*‖v n‖^2 ≤ (n : ℝ)*‖v n‖^2 := by
    intro n
    by_cases hn : m ≤ n
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg ‖v n‖)
    · have he := congrArg (fun z : Fock.Space => z n) hv
      rw [Fock.highSectorProjection_apply,ite_eq_right hn] at he
      have hz : v n = 0 := he.symm
      simp [hz]
  have hNs : Summable (fun n : ℕ => (n : ℝ)*‖v n‖^2) := hN
  calc
    _ = ∑' n : ℕ, (m : ℝ)*‖v n‖^2 := (hs.tsum_mul_left (m : ℝ)).symm
    _ ≤ ∑' n : ℕ, (n : ℝ)*‖v n‖^2 :=
      Summable.tsum_le_tsum hterms (hs.mul_left (m : ℝ)) hNs

theorem fiberForm_nonvacuum_lower (g lam : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 1)
    (hg : |g| ≤ 1/4) :
    (1-|g|)*Interaction.Bounds.energyKineticNorm P u ^ 2 +
      (1-|g|)*(energyNumberExpectation P u - ‖Energy.embedding P (u : EnergySpace P)‖^2) +
      (nonvacuumThreshold g-lam)*‖Energy.embedding P (u : EnergySpace P)‖^2 ≤
      ((Hamiltonian.form g P none).form u u).re - lam*‖Energy.embedding P (u : EnergySpace P)‖^2 := by
  have h := fiberForm_linear_lower g P (u : EnergySpace P) hg
  have he := Interaction.Bounds.energyKineticNorm_number_identity P (u : EnergySpace P)
  change Interaction.Bounds.energyKineticNorm P u ^ 2 + energyNumberExpectation P u = _ at he
  dsimp only [nonvacuumThreshold,sectorLinearConstant]
  nlinarith

theorem fiberForm_nonvacuum_coercive (g lam : ℝ) (P : Fock.Momentum) (u : Hamiltonian.HighEnergySpace P 1)
    (hg : |g| ≤ 1/4) (_hlam : lam < nonvacuumThreshold g) :
    min (1-|g|) ((nonvacuumThreshold g-lam)/2) * ‖u‖^2 ≤
      ((Hamiltonian.form g P none).form u u).re - lam*‖Energy.embedding P (u : EnergySpace P)‖^2 := by
  let a := min (1-|g|) ((nonvacuumThreshold g-lam)/2)
  have h1 : a ≤ 1-|g| := min_le_left _ _
  have h2 : 2*a ≤ nonvacuumThreshold g-lam := by dsimp [a]; linarith [min_le_right (1-|g|) ((nonvacuumThreshold g-lam)/2)]
  have hN := highEnergy_number_lower P 1 u
  simp only [Nat.cast_one,one_mul] at hN
  have hn : ‖u‖^2 = ‖Energy.embedding P (u : EnergySpace P)‖^2 +
      Energy.freeEnergy P (Energy.embedding P (u : EnergySpace P)) :=
    Energy.embedding_norm_identity P (u : EnergySpace P)
  have he := Interaction.Bounds.energyKineticNorm_number_identity P (u : EnergySpace P)
  change Interaction.Bounds.energyKineticNorm P u ^ 2 + energyNumberExpectation P u = _ at he
  have hk := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Interaction.Bounds.energyKineticNorm P u))
  have hnum := mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hN)
  have hm := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖Energy.embedding P (u : EnergySpace P)‖)
  have hb := fiberForm_nonvacuum_lower g lam P u hg
  change a*‖u‖^2 ≤ _
  nlinarith

theorem nonvacuum_coercivity_positive (g lam : ℝ) (hg : |g| ≤ 1/4)
    (hlam : lam < nonvacuumThreshold g) :
    0 < min (1-|g|) ((nonvacuumThreshold g-lam)/2) := by
  exact lt_min (by linarith) (by linarith)

end WeakCoupling.Interaction.Sectors
