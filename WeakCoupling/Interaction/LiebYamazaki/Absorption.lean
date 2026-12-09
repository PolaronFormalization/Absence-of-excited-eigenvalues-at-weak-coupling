module

public import WeakCoupling.Interaction.Bounds.LowBound
public import WeakCoupling.Interaction.LiebYamazaki.TailBound
public import WeakCoupling.Interaction.Bounds.KineticIdentity
public import WeakCoupling.Interaction.LiebYamazaki.SplittingRadius

/-!
# Commutator

Finite-cutoff Lieb–Yamazaki on the canonical core.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

def absorptionConstant : ℝ := max (14 * Analysis.Measure.unitBallVolume) (tailConstant^2 / 2)
def remainderConstant : ℝ := scalarRemainderConstant absorptionConstant

theorem absorptionConstant_pos : 0 < absorptionConstant :=
  (mul_pos (by norm_num) Analysis.Measure.unitBallVolume_pos).trans_le (le_max_left _ _)

theorem remainderConstant_pos : 0 < remainderConstant :=
  scalarRemainderConstant_pos _ absorptionConstant_pos.le

theorem tail_young (H g L theta D N : ℝ) (hL : 0 < L) (ht : 0 < theta) (hD : 0 ≤ D) :
    H * |g| / Real.sqrt L * Real.sqrt D * N ≤
      theta/2 * D + H^2 * g^2 / (2*theta*L) * N^2 := by
  have hy := two_mul_le_add_mul_sq (a := Real.sqrt D)
    (b := H * |g| / (2 * Real.sqrt L) * N) (show 0 < theta/2 by positivity)
  have he : theta/2 * (Real.sqrt D)^2 + (theta/2)⁻¹ * (H * |g| / (2 * Real.sqrt L) * N)^2 =
      theta/2 * D + H^2 * g^2 / (2*theta*L) * N^2 := by
    rw [Real.sq_sqrt hD]
    simp only [mul_pow,div_pow,sq_abs,Real.sq_sqrt hL.le]
    field_simp [ne_of_gt ht,ne_of_gt hL]
    
  calc
    _ = 2 * Real.sqrt D * (H * |g| / (2 * Real.sqrt L) * N) := by ring
    _ ≤ _ := hy.trans_eq he

theorem low_core_bound (g L : ℝ) (hL : 0 < L) (P : Fock.Momentum)
    (u : Fock.Core.domain) (theta : ℝ) (ht : 0 < theta) :
    ‖Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤
      theta/2 * ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Fock.Core.numberLift u))‖^2 +
        (absorptionConstant*g^2*L/theta) * ‖(u : Fock.Space)‖^2 := by
  have h := Interaction.Bounds.cutoffForm_low_bound g L hL P (Fock.Core.energyLift P u) theta ht
  rw [Interaction.Bounds.coreEnergyNumberCoordinates_eq,Fock.Core.energyLift_embedding] at h
  apply h.trans
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (le_max_left (14*Analysis.Measure.unitBallVolume) (tailConstant^2/2))
    (show 0 ≤ g^2*L/theta by positivity)
  unfold absorptionConstant
  convert hm using 1 <;> ring

theorem tail_core_young_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (u : Fock.Core.domain) (theta : ℝ) (ht : 0 < theta) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
      Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤
      theta/2 * (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) +
        (absorptionConstant*g^2/(theta*L)) * ‖Fock.Core.numberLift u‖^2 := by
  have hy := tail_young tailConstant g L theta
    (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) ‖Fock.Core.numberLift u‖ hL ht
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  apply (tail_core_bound g L Λ hL hLΛ P u).trans (hy.trans _)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hm := mul_le_mul_of_nonneg_right (le_max_right (14*Analysis.Measure.unitBallVolume) (tailConstant^2/2))
    (show 0 ≤ g^2/(theta*L) by positivity)
  unfold absorptionConstant
  convert hm using 1 <;> ring

end WeakCoupling.Interaction.LiebYamazaki