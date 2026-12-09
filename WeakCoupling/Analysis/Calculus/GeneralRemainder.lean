module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# General Remainder

Quantitative remainder calculus from first and second norm derivatives, without
assuming continuity of the second derivative.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology Interval
namespace WeakCoupling.Analysis.Calculus

variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem normDerivative_alongLine (f : D → F) (A : D →L[ℝ] F) (p h : D) (t : ℝ)
    (hf : HasFDerivAt f A (p+t • h)) :
    HasDerivAt (fun s : ℝ => f (p+s • h)) (A h) t := by
  have hline : HasDerivAt (fun s : ℝ => p+s • h) h t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const h).const_add p
  exact hf.comp_hasDerivAt t hline

omit [CompleteSpace F] in
theorem normDerivative_alongLine_apply (DF : D → D →L[ℝ] F)
    (B : D →L[ℝ] D →L[ℝ] F) (p h : D) (t : ℝ)
    (hDF : HasFDerivAt DF B (p+t • h)) :
    HasDerivAt (fun s : ℝ => DF (p+s • h) h) (B h h) t := by
  have hline := normDerivative_alongLine DF B p h t hDF
  have heval : HasFDerivAt (fun A : D →L[ℝ] F => A h) (ContinuousLinearMap.apply ℝ F h)
      (DF (p+t • h)) := (ContinuousLinearMap.apply ℝ F h).hasFDerivAt
  exact heval.comp_hasDerivAt t hline

omit [CompleteSpace F] in
theorem norm_secondDerivative_direction_bound (B : D →L[ℝ] D →L[ℝ] F) (h : D)
    (L : ℝ) (hB : ‖B‖ ≤ L) : ‖B h h‖ ≤ L * ‖h‖^2 := by
  calc
    ‖B h h‖ ≤ ‖B h‖ * ‖h‖ := (B h).le_opNorm h
    _ ≤ (‖B‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (B.le_opNorm h) (norm_nonneg h)
    _ = ‖B‖ * ‖h‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (sq_nonneg ‖h‖)

omit [CompleteSpace F] in
theorem norm_firstDerivative_segment_increment (DF : D → D →L[ℝ] F)
    (D2 : D → D →L[ℝ] D →L[ℝ] F) (p h : D) (L : ℝ)
    (hDF : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt DF (D2 (p+s • h)) (p+s • h))
    (hL : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖D2 (p+s • h)‖ ≤ L)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖DF (p+t • h) h - DF p h‖ ≤ L * t * ‖h‖^2 := by
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => DF (p+s • h) h)
    (f' := fun s : ℝ => D2 (p+s • h) h h) (a := 0) (b := 1)
    (fun s hs => (normDerivative_alongLine_apply DF (D2 (p+s • h)) p h s (hDF s hs)).hasDerivWithinAt)
    (fun s hs => norm_secondDerivative_direction_bound _ h L (hL s ⟨hs.1,hs.2.le⟩)) t ht
  calc
    _ ≤ (L * ‖h‖^2) * t := by simpa only [zero_smul,add_zero,sub_zero] using hm
    _ = _ := by ring

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_of_uniform_quadratic_remainder (F : ℝ → V) (D : V) (x C : ℝ)
    (h : ∀ t, ‖F t-F x-(t-x) • D‖ ≤ C*‖t-x‖^2) : HasDerivAt F D x := by
  apply HasDerivAt.of_isLittleO
  have hb : (fun t => F t-F x-(t-x) • D) =O[𝓝 x] (fun t => ‖t-x‖^2) :=
    Asymptotics.IsBigO.of_bound C (Eventually.of_forall (fun t => by
      simpa only [norm_pow,norm_norm] using h t))
  exact hb.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub x (by norm_num : 1 < (2 : ℕ)))

end WeakCoupling.Analysis.Calculus
