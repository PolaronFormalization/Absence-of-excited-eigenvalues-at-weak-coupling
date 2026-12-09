module

public import WeakCoupling.Interaction.Closedness
public import WeakCoupling.Interaction.SmallCoupling
public import WeakCoupling.Interaction.VacuumColumn
public import WeakCoupling.Interaction.SectorSelection
public import WeakCoupling.Hamiltonian.Uniqueness
public import WeakCoupling.Hamiltonian.CompressionAction
public import WeakCoupling.Symmetry.IndexedGraph

/-!
# Small cutoff interaction forms

The cutoff interaction satisfies the same diagonal smallness estimate as the limiting
interaction. Polarization gives the mixed form bound needed to represent the normalized
cutoff perturbation as a bounded operator.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

theorem interaction_diagonal_small (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (u : EnergySpace P) (hg1 : |g| ≤ 1) :
    ‖Interaction.cutoffForm g Λ hΛ P u u‖ ≤ (max 1 Interaction.LiebYamazaki.smallConstant * |g|)*‖u‖^2 := by
  by_cases hg : g = 0
  · subst g
    rw [Interaction.cutoffForm_zero_coupling]
    simp
  have hs : 0 < |g| := abs_pos.mpr hg
  have h := Interaction.LiebYamazaki.cutoff_bound_small g Λ hΛ P u |g| hs le_rfl
  change ‖Interaction.cutoffForm g Λ hΛ P u u‖ ≤ |g| * Energy.freeEnergy P (Energy.embedding P u) +
    (Interaction.LiebYamazaki.smallConstant*g^2/|g|)*‖Energy.embedding P u‖^2 at h
  have hr : Interaction.LiebYamazaki.smallConstant*g^2/|g| = Interaction.LiebYamazaki.smallConstant*|g| := by
    rw [← sq_abs g]
    field_simp [ne_of_gt hs]
  rw [hr] at h
  have hE := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Interaction.LiebYamazaki.smallConstant)
    (mul_nonneg (abs_nonneg g) (Interaction.freeEnergy_nonneg P (Energy.embedding P u)))
  have hU := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) Interaction.LiebYamazaki.smallConstant)
    (mul_nonneg (abs_nonneg g) (sq_nonneg ‖Energy.embedding P u‖))
  have he : Energy.freeEnergy P (Energy.embedding P u) + ‖Energy.embedding P u‖^2 = ‖u‖^2 := by
    linarith [Energy.embedding_norm_identity P u]
  calc
    _ ≤ |g| * Energy.freeEnergy P (Energy.embedding P u) + Interaction.LiebYamazaki.smallConstant*|g| * ‖Energy.embedding P u‖^2 := h
    _ ≤ max 1 Interaction.LiebYamazaki.smallConstant*(|g| * Energy.freeEnergy P (Energy.embedding P u)) +
        max 1 Interaction.LiebYamazaki.smallConstant*(|g| * ‖Energy.embedding P u‖^2) := by
      simpa only [one_mul,mul_assoc] using add_le_add hE hU
    _ = (max 1 Interaction.LiebYamazaki.smallConstant*|g|)*(Energy.freeEnergy P (Energy.embedding P u)+‖Energy.embedding P u‖^2) := by ring
    _ = _ := by rw [he]

theorem interaction_mixed_small (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (w u : EnergySpace P) (hg1 : |g| ≤ 1) :
    ‖Interaction.cutoffForm g Λ hΛ P w u‖ ≤ Interaction.mixedConstant * |g| * ‖w‖ * ‖u‖ := by
  have h := Analysis.Forms.diagonal_to_mixed_bound (MathPhys.BoundedForm.toForm (Interaction.cutoffForm g Λ hΛ P))
    (Interaction.cutoffForm_hermitian g Λ hΛ P)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (abs_nonneg g))
    (fun x => interaction_diagonal_small g Λ hΛ P x hg1) w u
  exact h.trans_eq (by unfold Interaction.mixedConstant; ring)

end WeakCoupling.Cutoff.Inverse
