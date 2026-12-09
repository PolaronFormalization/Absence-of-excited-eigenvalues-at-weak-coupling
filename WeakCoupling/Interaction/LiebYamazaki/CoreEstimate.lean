module

public import WeakCoupling.Interaction.LiebYamazaki.Absorption

/-!
# Core Estimate

The optimized low- and high-momentum bounds give the Lieb–Yamazaki estimate on the
bounded-momentum core.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

theorem cutoff_bound_core (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (u : Fock.Core.domain) (theta : ℝ) (ht : 0 < theta) :
    ‖Interaction.cutoffForm g Λ hΛ P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤
      theta * Energy.freeEnergy P (u : Fock.Space) +
        remainderConstant * (g^2/theta + g^4/theta^3) * ‖(u : Fock.Space)‖^2 := by
  let L := splittingRadius absorptionConstant g theta
  have hL1 : 1 ≤ L := splittingRadius_lower _ _ _
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let D : ℝ := ∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2
  let N : ℝ := ‖Analysis.HilbertSum.numberPower Fock.Sector (1/2) (Fock.numberFormRootInput (Fock.Core.numberLift u))‖^2
  let U : ℝ := ‖(u : Fock.Space)‖^2
  let V : ℝ := ‖Fock.Core.numberLift u‖^2
  let A : ℝ := absorptionConstant*g^2*L/theta
  let B : ℝ := absorptionConstant*g^2/(theta*L)
  let R : ℝ := remainderConstant*(g^2/theta+g^4/theta^3)
  let X : ℝ := ‖Interaction.cutoffForm g Λ hΛ P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hN : 0 ≤ N := sq_nonneg _
  have hU : 0 ≤ U := sq_nonneg _
  have hVnonneg : 0 ≤ V := sq_nonneg _
  have hC : 0 ≤ absorptionConstant := absorptionConstant_pos.le
  have hBnonneg : 0 ≤ B := by dsimp [B]; positivity
  have hB : B ≤ theta/2 := splittingRadius_tail absorptionConstant g theta ht
  have hR : A+B ≤ R := scalarRemainder_bound absorptionConstant g theta absorptionConstant_pos.le ht
  have hV : V = U+N := by
    simpa only [Fock.Core.numberLift_embedding] using Fock.numberForm_norm_identity (Fock.Core.numberLift u)
  have hE : D+N = Energy.freeEnergy P (u : Fock.Space) := Interaction.Bounds.coreKineticNumber_identity P u
  have hraw : X ≤ theta/2*N + A*U + theta/2*D + B*V := by
    by_cases hLΛ : L ≤ Λ
    · let a : ℂ := Interaction.cutoffForm g Λ hΛ P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)
      let b : ℂ := Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)
      have hl : ‖b‖ ≤ theta/2*N + A*U := low_core_bound g L hL P u theta ht
      have hh : ‖a-b‖ ≤ theta/2*D + B*V := tail_core_young_bound g L Λ hL hLΛ P u theta ht
      have htriangle : X ≤ ‖b‖+‖a-b‖ :=
        (congrArg (fun z : ℂ => ‖z‖) (show a = b+(a-b) by abel)).trans_le (norm_add_le b (a-b))
      calc
        X ≤ (theta/2*N + A*U) + (theta/2*D + B*V) := htriangle.trans (add_le_add hl hh)
        _ = _ := by ring
    · have hΛL : Λ ≤ L := (lt_of_not_ge hLΛ).le
      have hl := low_core_bound g Λ hΛ P u theta ht
      have hcoef : absorptionConstant*g^2*Λ/theta ≤ A := by
        have hm := mul_le_mul_of_nonneg_left hΛL
          (show 0 ≤ absorptionConstant*g^2/theta by positivity)
        dsimp only [A]
        convert hm using 1 <;> ring
      have hmass := mul_le_mul_of_nonneg_right hcoef hU
      have hl' : X ≤ theta/2*N + A*U := hl.trans (add_le_add (le_refl _) hmass)
      have hpad : 0 ≤ theta/2*D + B*V := add_nonneg (mul_nonneg (by positivity) hD) (mul_nonneg hBnonneg hVnonneg)
      linarith
  have hBN := mul_le_mul_of_nonneg_right hB hN
  have hDD := mul_le_mul_of_nonneg_right (show theta/2 ≤ theta by linarith) hD
  have hRU := mul_le_mul_of_nonneg_right hR hU
  rw [hV] at hraw
  change X ≤ theta * Energy.freeEnergy P (u : Fock.Space) + R*U
  rw [← hE]
  nlinarith

theorem cutoff_bound_small_core (g Λ : ℝ) (hΛ : 0 < Λ) (P : Fock.Momentum)
    (u : Fock.Core.domain) (theta : ℝ) (ht : 0 < theta) (hg : |g| ≤ theta) :
    ‖Interaction.cutoffForm g Λ hΛ P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤
      theta * Energy.freeEnergy P (u : Fock.Space) +
        (2*remainderConstant*g^2/theta) * ‖(u : Fock.Space)‖^2 := by
  have hg2 : g^2 ≤ theta^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg g) ht.le).mpr hg
  have hfrac : g^4/theta^3 ≤ g^2/theta := by
    apply (div_le_iff₀ (pow_pos ht 3)).mpr
    calc
      g^4 = g^2*g^2 := by ring
      _ ≤ g^2*theta^2 := mul_le_mul_of_nonneg_left hg2 (sq_nonneg g)
      _ = (g^2/theta)*theta^3 := by field_simp [ne_of_gt ht]
  have hrem : remainderConstant*(g^2/theta+g^4/theta^3) ≤ 2*remainderConstant*g^2/theta := by
    calc
      _ ≤ remainderConstant*(g^2/theta+g^2/theta) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hfrac) remainderConstant_pos.le
      _ = _ := by ring
  apply (cutoff_bound_core g Λ hΛ P u theta ht).trans
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hrem (sq_nonneg _))

end WeakCoupling.Interaction.LiebYamazaki