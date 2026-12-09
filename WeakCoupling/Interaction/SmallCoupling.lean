module

public import WeakCoupling.Interaction.SourceEstimates
public import WeakCoupling.Interaction.Zero

/-!
# Small Coupling

Uniform numerical constants control the interaction at small coupling. The constants are
chosen independently of total momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction

def mixedConstant : ℝ := 2*max 1 LiebYamazaki.smallConstant
def weakResolventConstant : ℝ := 3*mixedConstant
def dispersionConstant : ℝ := 16*mixedConstant^2

theorem mixedConstant_pos : 0 < mixedConstant :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))

theorem form_diagonal_small (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (hg1 : |g| ≤ 1) :
    ‖form g P u u‖ ≤ (max 1 LiebYamazaki.smallConstant * |g|)*‖u‖^2 := by
  by_cases hg : g = 0
  · subst g
    rw [form_zero_coupling]
    simp
  have hs : 0 < |g| := abs_pos.mpr hg
  have h := singular_liebYamazaki_small g P u |g| hs hg1 le_rfl
  have hr : LiebYamazaki.smallConstant*g^2/|g| = LiebYamazaki.smallConstant*|g| := by
    rw [← sq_abs g]
    field_simp [ne_of_gt hs]
  rw [hr] at h
  have hE := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) LiebYamazaki.smallConstant)
    (mul_nonneg (abs_nonneg g) (freeEnergy_nonneg P (Energy.embedding P u)))
  have hU := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) LiebYamazaki.smallConstant)
    (mul_nonneg (abs_nonneg g) (sq_nonneg ‖Energy.embedding P u‖))
  have he : Energy.freeEnergy P (Energy.embedding P u) + ‖Energy.embedding P u‖^2 = ‖u‖^2 := by
    linarith [Energy.embedding_norm_identity P u]
  calc
    _ ≤ |g| *Energy.freeEnergy P (Energy.embedding P u) +
        LiebYamazaki.smallConstant*|g| *‖Energy.embedding P u‖^2 := h
    _ ≤ max 1 LiebYamazaki.smallConstant*(|g| *Energy.freeEnergy P (Energy.embedding P u)) +
        max 1 LiebYamazaki.smallConstant*(|g| *‖Energy.embedding P u‖^2) := by
      simpa only [one_mul, mul_assoc] using add_le_add hE hU
    _ = (max 1 LiebYamazaki.smallConstant*|g|)*
        (Energy.freeEnergy P (Energy.embedding P u)+‖Energy.embedding P u‖^2) := by ring
    _ = _ := by rw [he]

theorem form_mixed_small (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P)
    (hg1 : |g| ≤ 1) :
    ‖form g P w u‖ ≤ mixedConstant*|g| *‖w‖*‖u‖ := by
  have h := Analysis.Forms.diagonal_to_mixed_bound (MathPhys.BoundedForm.toForm (form g P))
    (form_hermitian g P)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (abs_nonneg g))
    (fun x => form_diagonal_small g P x hg1) w u
  exact h.trans_eq (by unfold mixedConstant; ring)

end WeakCoupling.Interaction
