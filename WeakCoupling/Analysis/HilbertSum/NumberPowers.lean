module

public import MathPhys

public import WeakCoupling.Analysis.HilbertSum.Limits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Number powers on Hilbert sums

Diagonal number weights and their shifted powers are realized on their maximal square-
summability domains. The shifted and unshifted positive powers have the same domains,
with explicit comparison estimates and coordinate formulas.
-/

@[expose] public section
noncomputable section
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Analysis.HilbertSum

section ScalarDiagonal
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]

def numberDiagonal : lp E 2 →ₗ.[ℂ] lp E 2 := _root_.lp.diagonal E (fun n => (n : ℝ))
def shiftedNumberPower (r : ℝ) : lp E 2 →ₗ.[ℂ] lp E 2 := _root_.lp.diagonal E (fun n => ((n : ℝ)+1) ^ r)

def numberPowerCoefficient (r : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ r

def numberPower (r : ℝ) : lp E 2 →ₗ.[ℂ] lp E 2 := _root_.lp.diagonal E (numberPowerCoefficient r)

lemma numberPower_ne_zero (r : ℝ) (_hr : r ≠ 0) :
    numberPower E r = _root_.lp.diagonal E (fun n => (n : ℝ) ^ r) := rfl

lemma numberPower_one : numberPower E 1 = numberDiagonal E := by
  rw [numberPower_ne_zero E 1 one_ne_zero]
  simp only [Real.rpow_one,numberDiagonal]
lemma number_weight_bounds (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (n : ℝ)^r ≤ ((n : ℝ)+1)^r ∧
    ((n : ℝ)+1)^r ≤ (2 : ℝ)^r * max 1 ((n : ℝ)^r) := by
  constructor
  · exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hr
  · by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_add,Real.one_rpow]
      exact le_trans (Real.one_le_rpow (by norm_num) hr)
        (le_mul_of_one_le_right (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _))
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      calc
        ((n : ℝ)+1)^r ≤ (2*(n : ℝ))^r :=
          Real.rpow_le_rpow (by positivity) (by linarith) hr
        _ = (2 : ℝ)^r * (n : ℝ)^r := Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)
        _ ≤ (2 : ℝ)^r * max 1 ((n : ℝ)^r) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg (by norm_num) _)

lemma number_weight_sq_bound (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (((n : ℝ)+1)^r)^2 ≤ ((2 : ℝ)^r)^2 * (1+((n : ℝ)^r)^2) := by
  have h := (number_weight_bounds n r hr).2
  have ha := Real.rpow_nonneg (Nat.cast_nonneg n) r
  have hb := Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)+1) r
  have hc := Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) r
  have hs : (((n : ℝ)+1)^r)^2 ≤ ((2 : ℝ)^r * max 1 ((n : ℝ)^r))^2 :=
    pow_le_pow_left₀ hb h 2
  rw [mul_pow] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total ((n : ℝ)^r) 1 with hle | hge
  · rw [max_eq_left hle]; nlinarith [sq_nonneg ((n : ℝ)^r)]
  · rw [max_eq_right hge]; linarith

lemma rpow_square (x r : ℝ) (hx : 0 ≤ x) : (x^r)^2 = x^(2*r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

lemma shiftedNumberPower_domain (r : ℝ) (u : lp E 2) :
    u ∈ (shiftedNumberPower E r).domain ↔
      Summable (fun n : ℕ => ((n : ℝ)+1)^(2*r)*‖u n‖^2) := by
  rw [shiftedNumberPower,_root_.lp.diagonal_domain_iff]
  simp only [rpow_square _ _ (by positivity : 0 ≤ (Nat.cast _ : ℝ)+1)]

lemma numberPower_domain (r : ℝ) (hr : 0 < r) (u : lp E 2) :
    u ∈ (numberPower E r).domain ↔
      Summable (fun n : ℕ => (n : ℝ)^(2*r)*‖u n‖^2) := by
  rw [numberPower_ne_zero E r (ne_of_gt hr),_root_.lp.diagonal_domain_iff]
  simp only [rpow_square _ _ (Nat.cast_nonneg _)]

lemma numberPower_domain_eq (r : ℝ) (hr : 0 < r) :
    (numberPower E r).domain = (shiftedNumberPower E r).domain := by
  apply Submodule.ext
  intro u
  rw [numberPower_ne_zero E r (ne_of_gt hr),shiftedNumberPower,
    _root_.lp.diagonal_domain_iff,_root_.lp.diagonal_domain_iff]
  constructor
  · intro h
    have hu := (Analysis.memℓp_two_iff_sq (fun n => u n)).mp (lp.memℓp u)
    have hmajor := (hu.add h).mul_left (((2 : ℝ)^r)^2)
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ hmajor
    intro n
    calc
      (((n : ℝ)+1)^r)^2 * ‖u n‖^2 ≤
          (((2 : ℝ)^r)^2 * (1+((n : ℝ)^r)^2)) * ‖u n‖^2 :=
        mul_le_mul_of_nonneg_right (number_weight_sq_bound n r hr.le) (sq_nonneg _)
      _ = ((2 : ℝ)^r)^2 * (‖u n‖^2 + ((n : ℝ)^r)^2*‖u n‖^2) := by ring
  · intro h
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _ h
    intro n
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg n) r)
        (number_weight_bounds n r hr.le).1 2) (sq_nonneg _)

lemma numberPower_apply (r : ℝ) (_hr : r ≠ 0)
    (u : (numberPower E r).domain) (n : ℕ) :
    numberPower E r u n = (↑((n : ℝ)^r) : ℂ) • (u : lp E 2) n := rfl

lemma shiftedNumberPower_apply (r : ℝ)
    (u : (shiftedNumberPower E r).domain) (n : ℕ) :
    shiftedNumberPower E r u n = (↑(((n : ℝ)+1)^r) : ℂ) • (u : lp E 2) n := rfl

def shiftedNumberInput (r : ℝ) (hr : 0 < r) (u : (numberPower E r).domain) :
    (shiftedNumberPower E r).domain := ⟨u, by
  rw [← numberPower_domain_eq E r hr]
  exact u.property⟩

lemma numberPower_norm_sq (r : ℝ) (hr : r ≠ 0) (u : (numberPower E r).domain) :
    ‖numberPower E r u‖^2 = ∑' n : ℕ, ((n : ℝ)^r)^2*‖(u : lp E 2) n‖^2 := by
  rw [Analysis.lp_norm_sq]
  apply tsum_congr
  intro n
  rw [numberPower_apply E r hr,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma numberDiagonal_apply (u : (numberDiagonal E).domain) (n : ℕ) :
    numberDiagonal E u n = (n : ℂ) • (u : lp E 2) n := rfl

end ScalarDiagonal

end WeakCoupling.Analysis.HilbertSum