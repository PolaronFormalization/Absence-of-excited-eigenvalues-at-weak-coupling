module

public import WeakCoupling.SmallCoupling.Cutoffs

/-!
# Absorption

A finite enlargement of the numerical constants makes all required errors small under
one positive coupling cutoff.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.SmallCoupling

theorem finite_absorption (sigma Cbase : ℝ) (hsigma : 0 < sigma) (hbase : 0 ≤ Cbase) :
    ∃ Cm : ℝ, Cbase ≤ Cm ∧ 0 ≤ Cm ∧ 1/(2*Real.sqrt (1+Cm)) ≤ sigma ∧
      ∀ sPre K I : ℝ, auxiliaryCutoff sPre Cm K I ≤ sigma := by
  let Cm := Cbase+(sigma⁻¹)^2+1
  have hCm : 0 ≤ Cm := by dsimp [Cm]; positivity
  have hbaseCm : Cbase ≤ Cm := by dsimp [Cm]; nlinarith [sq_nonneg sigma⁻¹]
  have harg : 0 < 1+Cm := by linarith
  have hr : 0 < Real.sqrt (1+Cm) := Real.sqrt_pos.mpr harg
  have hsqrt : sigma⁻¹ ≤ Real.sqrt (1+Cm) := by
    have hh := Real.sq_sqrt harg.le
    have hi : 0 < sigma⁻¹ := inv_pos.mpr hsigma
    dsimp [Cm] at hh
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsqrt hsigma.le
  rw [mul_inv_cancel₀ hsigma.ne'] at hmul
  have hsmall : 1/(2*Real.sqrt (1+Cm)) ≤ sigma := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr)).mpr
    nlinarith
  refine ⟨Cm,hbaseCm,hCm,hsmall,?_⟩
  intro sPre K I
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans hsmall

def etaBound (_I K : ℝ) : ℝ := 16*K/3
def kernelBound (I K : ℝ) : ℝ := K*I*etaBound I K
def zeroBound (I K : ℝ) : ℝ := (4/3)*(K+kernelBound I K)
def comparisonBound (I K : ℝ) : ℝ := (8/3)*(K+2*K*I*zeroBound I K)
def quadraticBound (I K : ℝ) : ℝ := zeroBound I K+comparisonBound I K
def linearResponseBound (I K : ℝ) : ℝ := I*quadraticBound I K
def quadraticResponseBound (I _K : ℝ) : ℝ := 2*I
def sourceResponseBound (I K : ℝ) : ℝ := K*I*(etaBound I K+comparisonBound I K+zeroBound I K)
def commonBound (I K : ℝ) : ℝ := max 1 (max K (max (linearResponseBound I K) (max (quadraticResponseBound I K) (sourceResponseBound I K))))
def positivityCutoff (sAux I K : ℝ) : ℝ := min (sAux/2) (1/(4*commonBound I K))

theorem comparison_dominance (I K : ℝ) (hI : 1 ≤ I) (hK : 1 ≤ K) :
    K ≤ etaBound I K ∧ K ≤ zeroBound I K ∧ K ≤ comparisonBound I K ∧
      K ≤ quadraticBound I K ∧ K ≤ linearResponseBound I K ∧ I ≤ quadraticResponseBound I K ∧ K ≤ sourceResponseBound I K := by
  have hI0 : 0 ≤ I := le_trans zero_le_one hI
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  have he : K ≤ etaBound I K := by dsimp [etaBound]; linarith
  have he0 : 0 ≤ etaBound I K := hK0.trans he
  have hj0 : 0 ≤ kernelBound I K := mul_nonneg (mul_nonneg hK0 hI0) he0
  have hz : K ≤ zeroBound I K := by dsimp [zeroBound]; linarith
  have hz0 : 0 ≤ zeroBound I K := hK0.trans hz
  have hd : K ≤ comparisonBound I K := by
    have hh : 0 ≤ 2*K*I*zeroBound I K := by positivity
    dsimp [comparisonBound]
    linarith
  have hd0 : 0 ≤ comparisonBound I K := hK0.trans hd
  have hsharp : K ≤ quadraticBound I K := by dsimp [quadraticBound]; linarith
  have hsharp0 : 0 ≤ quadraticBound I K := hK0.trans hsharp
  have hu : K ≤ linearResponseBound I K := hsharp.trans (by
    simpa only [linearResponseBound,one_mul] using mul_le_mul_of_nonneg_right hI hsharp0)
  have ht : I ≤ quadraticResponseBound I K := by dsimp [quadraticResponseBound]; linarith
  have hsum : 1 ≤ etaBound I K+comparisonBound I K+zeroBound I K := by linarith
  have hki : K ≤ K*I := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hI hK0
  have hn : K ≤ sourceResponseBound I K := hki.trans (by
    simpa only [sourceResponseBound,mul_one] using mul_le_mul_of_nonneg_left hsum (mul_nonneg hK0 hI0))
  exact ⟨he,hz,hd,hsharp,hu,ht,hn⟩

theorem commonC_dominance (I K : ℝ) :
    1 ≤ commonBound I K ∧ K ≤ commonBound I K ∧ linearResponseBound I K ≤ commonBound I K ∧
      quadraticResponseBound I K ≤ commonBound I K ∧ sourceResponseBound I K ≤ commonBound I K := by
  simp only [commonBound]
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

theorem finalCutoff_pos (sAux I K : ℝ) (hs : 0 < sAux) :
    0 < positivityCutoff sAux I K := by
  have hC : 0 < commonBound I K := lt_of_lt_of_le zero_lt_one (commonC_dominance I K).1
  unfold positivityCutoff
  positivity

end WeakCoupling.SmallCoupling
