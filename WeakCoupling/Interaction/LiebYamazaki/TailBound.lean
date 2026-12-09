module

public import WeakCoupling.Interaction.LiebYamazaki.CommutatorForm
public import WeakCoupling.Interaction.LiebYamazaki.MomentumIdentity
public import WeakCoupling.Interaction.Bounds.Linearity
public import WeakCoupling.Interaction.Bounds.CoreForms

/-!
# High Bound

The finite-cutoff high-momentum estimate on the canonical core.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

def tailConstant : ℝ := 4 * Real.sqrt (42 * Analysis.Measure.unitBallVolume)

theorem tailConstant_pos : 0 < tailConstant := by
  unfold tailConstant
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) Analysis.Measure.unitBallVolume_pos))

theorem coreSkewField_bound (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    ‖coreSkewField f u‖ ≤ 2 * ‖f‖ * ‖Fock.Core.numberLift u‖ := by
  have ha : ‖Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)‖ ≤ ‖f‖ * ‖Fock.Core.numberLift u‖ :=
    ((Fock.Field.annihilationRestriction f).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Fock.Field.annihilationRestriction_opNorm f) (norm_nonneg _))
  have hc : ‖Fock.Field.creationRestriction f (Fock.Core.numberLift u)‖ ≤ ‖f‖ * ‖Fock.Core.numberLift u‖ :=
    ((Fock.Field.creationRestriction f).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Fock.Field.creationRestriction_opNorm f) (norm_nonneg _))
  have htriangle : ‖coreSkewField f u‖ ≤ ‖Fock.Field.creationRestriction f (Fock.Core.numberLift u)‖ +
      ‖Fock.Field.annihilationRestriction f (Fock.Core.numberLift u)‖ :=
    norm_sub_le (Fock.Field.creationRestriction f (Fock.Core.numberLift u)) (Fock.Field.annihilationRestriction f (Fock.Core.numberLift u))
  exact htriangle.trans ((add_le_add hc ha).trans_eq (by ring))

theorem vector_sum_sqrt_bound (g L Λ : ℝ) (hL : 0 < L) :
    Real.sqrt (∑ j : Fin 3, ‖vectorL2 g L Λ hL j‖^2) ≤
      Real.sqrt (42 * Analysis.Measure.unitBallVolume) * |g| / Real.sqrt L := by
  have hc : 0 ≤ 42 * Analysis.Measure.unitBallVolume := mul_nonneg (by norm_num) Analysis.Measure.unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (vectorL2_sum_norm_sq g L Λ hL)
  simpa only [Real.sqrt_div (mul_nonneg hc (sq_nonneg g)),Real.sqrt_mul hc,Real.sqrt_sq_eq_abs] using h

theorem tailPairing_bound (g L Λ : ℝ) (hL : 0 < L) (P : Fock.Momentum) (u : Fock.Core.domain) :
    |∑ j : Fin 3, 2 * (⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).re| ≤
      tailConstant * |g| / Real.sqrt L *
        Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) * ‖Fock.Core.numberLift u‖ := by
  have hterm (j : Fin 3) :
      |2 * (⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).re| ≤
        4 * ‖Interaction.Bounds.coreKineticComponent P j u‖ * ‖vectorL2 g L Λ hL j‖ * ‖Fock.Core.numberLift u‖ := by
    have hi := (Complex.abs_re_le_norm
      ⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).trans
        (norm_inner_le_norm _ _)
    calc
      _ = 2 * |(⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).re| := by
        rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (‖Interaction.Bounds.coreKineticComponent P j u‖ * ‖coreSkewField (vectorL2 g L Λ hL j) u‖) :=
        mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = (2 * ‖Interaction.Bounds.coreKineticComponent P j u‖) * ‖coreSkewField (vectorL2 g L Λ hL j) u‖ := by ring
      _ ≤ (2 * ‖Interaction.Bounds.coreKineticComponent P j u‖) *
          (2 * ‖vectorL2 g L Λ hL j‖ * ‖Fock.Core.numberLift u‖) :=
        mul_le_mul_of_nonneg_left (coreSkewField_bound _ u) (by positivity)
      _ = _ := by ring
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j : Fin 3 => ‖Interaction.Bounds.coreKineticComponent P j u‖) (fun j : Fin 3 => ‖vectorL2 g L Λ hL j‖)
  calc
    _ ≤ ∑ j : Fin 3, |2 * (⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).re| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, 4 * ‖Interaction.Bounds.coreKineticComponent P j u‖ * ‖vectorL2 g L Λ hL j‖ * ‖Fock.Core.numberLift u‖ :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = 4 * (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖ * ‖vectorL2 g L Λ hL j‖) * ‖Fock.Core.numberLift u‖ := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 4 * (Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) *
        Real.sqrt (∑ j : Fin 3, ‖vectorL2 g L Λ hL j‖^2)) * ‖Fock.Core.numberLift u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCS (by norm_num)) (norm_nonneg _)
    _ ≤ 4 * (Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) *
        (Real.sqrt (42 * Analysis.Measure.unitBallVolume) * |g| / Real.sqrt L)) * ‖Fock.Core.numberLift u‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 4)
      exact mul_le_mul_of_nonneg_left (vector_sum_sqrt_bound g L Λ hL) (Real.sqrt_nonneg _)
    _ = _ := by unfold tailConstant; ring

theorem tail_core_identity (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (u : Fock.Core.domain) (S : ℕ) (hSpos : 1 ≤ S)
    (hS : max 1 Λ ≤ (S : ℝ)) :
    (Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
      Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)).re =
        ∑ j : Fin 3, 2 * (⟪Interaction.Bounds.coreKineticComponent P j u,coreSkewField (vectorL2 g L Λ hL j) u⟫_ℂ).re := by
  let F := Interaction.Bounds.energyInteractionAddHom P
  have he : Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P - Interaction.cutoffForm g L hL P =
      ∑ j : Fin 3, Interaction.smearedForm P (Fock.Commutators.momentumSmearing j S (vectorL2 g L Λ hL j)) := by
    calc
      _ = F (Interaction.cutoffFormFactorL2 g Λ (hL.trans_le hLΛ) - Interaction.cutoffFormFactorL2 g L hL) := by
        change F (Interaction.cutoffFormFactorL2 g Λ (hL.trans_le hLΛ)) - F (Interaction.cutoffFormFactorL2 g L hL) = _
        exact (map_sub F _ _).symm
      _ = F (∑ j : Fin 3, Fock.Commutators.momentumSmearing j S (vectorL2 g L Λ hL j)) :=
        congrArg F (vector_momentumSmearing_sum g L Λ hL hLΛ S hS).symm
      _ = _ := map_sum F _ _
  have heval := congrArg (fun Q : MathPhys.BoundedForm (EnergySpace P) =>
    (Q (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)).re) he
  simp only [sub_apply,sum_apply,Complex.re_sum] at heval
  apply heval.trans
  apply Finset.sum_congr rfl
  intro j _
  rw [Interaction.Bounds.smearedForm_core_apply]
  exact momentum_field_commutator_form P j S hSpos (vectorL2 g L Λ hL j)
    (vectorL2_support_nat g L Λ hL S hS j) u

theorem tail_core_re_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (u : Fock.Core.domain) :
    |(Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
      Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)).re| ≤
      tailConstant * |g| / Real.sqrt L *
        Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) * ‖Fock.Core.numberLift u‖ := by
  obtain ⟨S,hS⟩ := exists_nat_ge (max 1 Λ)
  have hSpos : 1 ≤ S := by exact_mod_cast ((le_max_left 1 Λ).trans hS)
  rw [tail_core_identity g L Λ hL hLΛ P u S hSpos hS]
  exact tailPairing_bound g L Λ hL P u

theorem tail_core_bound (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (P : Fock.Momentum) (u : Fock.Core.domain) :
    ‖Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
      Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)‖ ≤
      tailConstant * |g| / Real.sqrt L *
        Real.sqrt (∑ j : Fin 3, ‖Interaction.Bounds.coreKineticComponent P j u‖^2) * ‖Fock.Core.numberLift u‖ := by
  let z : ℂ := Interaction.cutoffForm g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u) -
    Interaction.cutoffForm g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u)
  have hz : z = star z := by
    dsimp [z]
    rw [map_sub]
    exact congrArg₂ (fun a b : ℂ => a-b)
      (Interaction.cutoffForm_hermitian g Λ (hL.trans_le hLΛ) P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u))
      (Interaction.cutoffForm_hermitian g L hL P (Fock.Core.energyLift P u) (Fock.Core.energyLift P u))
  have him : z.im = 0 := by
    have hi := congrArg Complex.im hz
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  have he : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using him
  calc
    _ = |z.re| := by
      change ‖z‖ = _
      rw [he,Complex.norm_real,Real.norm_eq_abs]
      simp only [Complex.ofReal_re]
    _ ≤ _ := tail_core_re_bound g L Λ hL hLΛ P u

end WeakCoupling.Interaction.LiebYamazaki