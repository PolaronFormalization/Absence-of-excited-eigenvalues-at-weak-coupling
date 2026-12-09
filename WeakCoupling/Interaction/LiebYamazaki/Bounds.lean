module

public import WeakCoupling.Interaction.LiebYamazaki.FormEstimate
public import WeakCoupling.Interaction.LiebYamazaki.SharpTail

/-!
# Lieb Yamazaki

The Lieb–Yamazaki inequalities for finite-cutoff fields on the full fiber form domain,
with explicit coupling and ultraviolet-tail bounds.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Interaction.LiebYamazaki

def smallConstant : ℝ := 2*remainderConstant

theorem smallConstant_pos : 0 < smallConstant :=
  mul_pos (by norm_num) remainderConstant_pos

theorem cutoff_bound_of_le_one (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (x : EnergySpace P) (theta : ℝ) (ht : 0 < theta) (_ht1 : theta ≤ 1) :
    ‖Interaction.cutoffForm g Λ hΛ P x x‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P x) +
      remainderConstant*(g^2/theta+g^4/theta^3)*‖Energy.embedding P x‖^2 :=
  cutoff_bound g Λ hΛ P x theta ht

theorem cutoff_bound_small_of_le_one (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (x : EnergySpace P) (theta : ℝ) (ht : 0 < theta) (_ht1 : theta ≤ 1) (hg : |g| ≤ theta) :
    ‖Interaction.cutoffForm g Λ hΛ P x x‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P x) +
      (smallConstant*g^2/theta)*‖Energy.embedding P x‖^2 :=
  cutoff_bound_small g Λ hΛ P x theta ht hg

theorem tail_bound_number_of_one_le (g L Λ : ℝ) (hL : 1 ≤ L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (x : EnergySpace P) :
    ‖Interaction.cutoffForm g Λ ((zero_lt_one.trans_le hL).trans_le hLΛ) P x x -
      Interaction.cutoffForm g L (zero_lt_one.trans_le hL) P x x‖ ≤
      tailConstant*|g|/Real.sqrt L * Interaction.Bounds.energyKineticNorm P x *
        ‖Analysis.HilbertSum.shiftedNumberPower Fock.Sector (1/2)
          (Analysis.HilbertSum.shiftedNumberInput Fock.Sector (1/2) (by positivity)
            (Fock.numberFormRootInput (Energy.numberCoordinates P x)))‖ :=
  tail_bound_number g L Λ (zero_lt_one.trans_le hL) hLΛ P x

end WeakCoupling.Interaction.LiebYamazaki