module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Operators

/-!
# Number bounds for kernel operators

Creation and annihilation satisfy square-root-number estimates. These bounds place the free energy domain inside their domains and control the field forms used in the interaction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

section NumberBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : ℕ → Type*} [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
  (R : ∀ n, G n ≃ₗᵢ[ℂ] kernelFixed (E := E) n) (F : OperatorValuedBosonKernel E)

lemma rootNumberCoefficient (n : ℕ) : Analysis.HilbertSum.numberPowerCoefficient (1/2) n = Real.sqrt n := by
  simp [Analysis.HilbertSum.numberPowerCoefficient,Real.sqrt_eq_rpow]

lemma sectorCreation_rootBound (u : (Analysis.HilbertSum.shiftedNumberPower G (1/2)).domain) (n : ℕ) :
    ‖sectorCreation R F n ((u : lp G 2) n)‖ ≤ ‖F‖ * ‖Analysis.HilbertSum.shiftedNumberPower G (1/2) u n‖ := by
  calc
    _ ≤ (Real.sqrt (n+1 : ℕ) * ‖F‖) * ‖(u : lp G 2) n‖ :=
      ((sectorCreation R F n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (sectorCreation_norm R F n) (norm_nonneg _))
    _ = _ := by
      rw [Analysis.HilbertSum.shiftedNumberPower_apply,norm_smul,Complex.norm_real,← Real.sqrt_eq_rpow,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),Nat.cast_add,Nat.cast_one]
      ring

lemma sectorAnnihilation_rootBound (u : (Analysis.HilbertSum.numberPower G (1/2)).domain) (n : ℕ) :
    ‖sectorAnnihilation R F n ((u : lp G 2) (n+1))‖ ≤ ‖F‖ * ‖Analysis.HilbertSum.numberPower G (1/2) u (n+1)‖ := by
  calc
    _ ≤ (Real.sqrt (n+1 : ℕ) * ‖F‖) * ‖(u : lp G 2) (n+1)‖ :=
      ((sectorAnnihilation R F n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (sectorAnnihilation_norm R F n) (norm_nonneg _))
    _ = _ := by
      change _ = ‖F‖ * ‖(Analysis.HilbertSum.numberPowerCoefficient (1/2) (n+1) : ℂ) • (u : lp G 2) (n+1)‖
      rw [rootNumberCoefficient,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring

lemma creation_mem_shiftedRoot (u : (Analysis.HilbertSum.shiftedNumberPower G (1/2)).domain) :
    (u : lp G 2) ∈ (_root_.lp.raise (sectorCreation R F)).domain := by
  let w := Analysis.HilbertSum.shiftedNumberPower G (1/2) u
  have hs : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  apply (_root_.lp.raise_domain_iff _ _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs.mul_left (‖F‖^2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (sectorCreation_rootBound R F u n) 2

lemma annihilation_mem_root (u : (Analysis.HilbertSum.numberPower G (1/2)).domain) :
    (u : lp G 2) ∈ (_root_.lp.lower (sectorAnnihilation R F)).domain := by
  let w := Analysis.HilbertSum.numberPower G (1/2) u
  have hs : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  have hs' : Summable (fun n => ‖w (n+1)‖^2) := (summable_nat_add_iff 1).mpr hs
  apply (_root_.lp.lower_domain_iff _ _).mpr
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hs'.mul_left (‖F‖^2))
  intro n
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (sectorAnnihilation_rootBound R F u n) 2

lemma creation_root_norm (u : (Analysis.HilbertSum.shiftedNumberPower G (1/2)).domain) :
    ‖_root_.lp.raise (sectorCreation R F) ⟨u,creation_mem_shiftedRoot R F u⟩‖ ≤
      ‖F‖ * ‖Analysis.HilbertSum.shiftedNumberPower G (1/2) u‖ := by
  let v := _root_.lp.raise (sectorCreation R F) ⟨u,creation_mem_shiftedRoot R F u⟩
  let w := Analysis.HilbertSum.shiftedNumberPower G (1/2) u
  change ‖v‖ ≤ ‖F‖ * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg F.opNorm_nonneg (norm_nonneg w))).mp
  have hv : Summable (fun n => ‖v n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp v.property
  have hv' : Summable (fun n => ‖v (n+1)‖^2) := (summable_nat_add_iff 1).mpr hv
  have hw : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  rw [WeakCoupling.Analysis.lp_norm_sq,mul_pow,WeakCoupling.Analysis.lp_norm_sq,hv.tsum_eq_zero_add,
    show v 0 = 0 from _root_.lp.raise_zero _ _,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_add,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv' (hw.mul_left _)
  intro n
  rw [← mul_pow]
  have he : v (n+1) = sectorCreation R F n ((u : lp G 2) n) := _root_.lp.raise_succ _ _ n
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (sectorCreation_rootBound R F u n) 2

lemma annihilation_root_norm (u : (Analysis.HilbertSum.numberPower G (1/2)).domain) :
    ‖_root_.lp.lower (sectorAnnihilation R F) ⟨u,annihilation_mem_root R F u⟩‖ ≤
      ‖F‖ * ‖Analysis.HilbertSum.numberPower G (1/2) u‖ := by
  let v := _root_.lp.lower (sectorAnnihilation R F) ⟨u,annihilation_mem_root R F u⟩
  let w := Analysis.HilbertSum.numberPower G (1/2) u
  change ‖v‖ ≤ ‖F‖ * ‖w‖
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg F.opNorm_nonneg (norm_nonneg w))).mp
  have hv : Summable (fun n => ‖v n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp v.property
  have hw : Summable (fun n => ‖w n‖^2) := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp w.property
  have hw' : Summable (fun n => ‖w (n+1)‖^2) := (summable_nat_add_iff 1).mpr hw
  have hw₀ : w 0 = 0 := by
    change (Analysis.HilbertSum.numberPowerCoefficient (1/2) 0 : ℂ) • (u : lp G 2) 0 = 0
    rw [rootNumberCoefficient,Nat.cast_zero,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]
  rw [WeakCoupling.Analysis.lp_norm_sq,mul_pow,WeakCoupling.Analysis.lp_norm_sq,hw.tsum_eq_zero_add,
    hw₀,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv (hw'.mul_left _)
  intro n
  rw [← mul_pow]
  have he : v n = sectorAnnihilation R F n ((u : lp G 2) (n+1)) := _root_.lp.lower_apply _ _ n
  rw [he]
  exact pow_le_pow_left₀ (norm_nonneg _) (sectorAnnihilation_rootBound R F u n) 2

end NumberBounds
end WeakCoupling.Fock
