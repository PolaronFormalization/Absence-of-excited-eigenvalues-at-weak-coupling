module

public import WeakCoupling.Interaction.Closedness
public import WeakCoupling.Interaction.SmallCoupling
public import WeakCoupling.Interaction.VacuumColumn
public import WeakCoupling.Interaction.SectorSelection
public import WeakCoupling.Hamiltonian.Uniqueness
public import WeakCoupling.Hamiltonian.CompressionAction
public import WeakCoupling.Symmetry.IndexedGraph

/-!
# Interaction — Sectors — Bounds

Lower bounds for the fiber form on nonvacuum and higher-particle sectors at small
coupling.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Interaction.Sectors

def sectorEnergyConstant : ℝ := 2*Interaction.LiebYamazaki.smallConstant
def sectorLinearConstant : ℝ := 1+Interaction.LiebYamazaki.smallConstant
def sectorQuadraticConstant : ℝ := 4*Interaction.LiebYamazaki.smallConstant
def nonvacuumThreshold (g : ℝ) : ℝ := 1-sectorLinearConstant*|g|

theorem sectorEnergyConstant_pos : 0 < sectorEnergyConstant :=
  mul_pos (by norm_num) Interaction.LiebYamazaki.smallConstant_pos

theorem fiberForm_global_lower (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (hg : |g| ≤ 1/4) :
    -(sectorEnergyConstant*|g|^2)*‖Energy.embedding P u‖^2 ≤
      ((Hamiltonian.form g P none).form u u).re := by
  have hb := Interaction.singular_liebYamazaki_small g P u (1/2 : ℝ) (by norm_num) (by norm_num)
    (hg.trans (by norm_num : (1/4 : ℝ) ≤ 1/2))
  have hl := neg_le_of_abs_le ((Complex.abs_re_le_norm (Interaction.form g P u u)).trans hb)
  have hn := Interaction.freeEnergy_nonneg P (Energy.embedding P u)
  rw [Hamiltonian.form_singular_apply,Complex.add_re,Energy.Domains.freeForm_physical_energy]
  dsimp only [sectorEnergyConstant]
  rw [sq_abs]
  nlinarith

theorem fiberForm_linear_lower (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (hg : |g| ≤ 1/4) :
    (1-|g|)*Energy.freeEnergy P (Energy.embedding P u) -
      Interaction.LiebYamazaki.smallConstant * |g| * ‖Energy.embedding P u‖^2 ≤ ((Hamiltonian.form g P none).form u u).re := by
  by_cases hz : g = 0
  · subst g
    rw [Hamiltonian.form_singular_apply,Interaction.form_zero_coupling]
    simp only [abs_zero,sub_zero,mul_zero,zero_mul,zero_apply,add_zero,one_mul]
    exact (Energy.Domains.freeForm_physical_energy P u).ge
  have hs : 0 < |g| := abs_pos.mpr hz
  have hb := Interaction.singular_liebYamazaki_small g P u |g| hs
    (hg.trans (by norm_num : (1/4 : ℝ) ≤ 1)) le_rfl
  have hratio : Interaction.LiebYamazaki.smallConstant*g^2/|g| = Interaction.LiebYamazaki.smallConstant * |g| := by
    rw [← sq_abs g]
    field_simp [ne_of_gt hs]
  rw [hratio] at hb
  have hl := neg_le_of_abs_le ((Complex.abs_re_le_norm (Interaction.form g P u u)).trans hb)
  rw [Hamiltonian.form_singular_apply,Complex.add_re,Energy.Domains.freeForm_physical_energy]
  nlinarith

end WeakCoupling.Interaction.Sectors
