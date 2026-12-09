module

public import WeakCoupling.Interaction.MixedError
public import WeakCoupling.Interaction.LiebYamazaki.Bounds

/-!
# Source Estimates

The singular interaction satisfies diagonal and mixed bounds in the free energy norm,
with constants uniform in total momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction

theorem singular_liebYamazaki (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (theta : ℝ) (ht : 0 < theta) (_ht1 : theta ≤ 1) :
    ‖form g P u u‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P u) +
      LiebYamazaki.remainderConstant*(g^2/theta+g^4/theta^3)*‖Energy.embedding P u‖^2 :=
  liebYamazaki_singular g P u theta ht

theorem singular_liebYamazaki_small (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (theta : ℝ) (ht : 0 < theta) (_ht1 : theta ≤ 1) (hg : |g| ≤ theta) :
    ‖form g P u u‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P u) +
      (LiebYamazaki.smallConstant*g^2/theta)*‖Energy.embedding P u‖^2 :=
  liebYamazaki_singular_small g P u theta ht hg

theorem singular_cutoff_error (g Λ : ℝ) (hΛ : 1 ≤ Λ) (P : Fock.Momentum) (w u : EnergySpace P) :
    ‖(form g P - cutoffForm g Λ (zero_lt_one.trans_le hΛ) P) w u‖ ≤
      (LiebYamazaki.tailConstant*|g|/Real.sqrt Λ)*‖w‖*‖u‖ :=
  form_mixed_error g Λ (zero_lt_one.trans_le hΛ) P w u

end WeakCoupling.Interaction
