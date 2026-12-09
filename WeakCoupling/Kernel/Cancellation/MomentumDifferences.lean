module

public import WeakCoupling.Analysis.FiniteDifferences.RectangleBounds
public import WeakCoupling.Kernel.Regularity.PhysicalDerivativeBounds
public import WeakCoupling.Kernel.Cancellation.Vanishing

/-!
# Momentum Differences

Cancellation estimates for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

theorem momentumDifferences_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
      (∀ q : Fock.Momentum, |Kernel.Regularity.psi e he g hg hs P q-Kernel.Regularity.psi e he g hg hs 0 q| ≤ C*‖P‖*Analysis.Measure.omega q) ∧
      ∀ q r : Fock.Momentum, |Kernel.Regularity.remainderKernel e he g hg hs P q r-Kernel.Regularity.remainderKernel e he g hg hs 0 q r| ≤
        C*‖P‖*Analysis.Measure.omega q*Analysis.Measure.omega r := by
  obtain ⟨M,hM,hB⟩ := Kernel.Regularity.c_product_iterated_uniform
  let A := (1+‖Analysis.FiniteDifferences.rectangularQRInclusion‖)^2
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4*A*M,by positivity,?_⟩
  intro e he g hg hs P hP
  let F := fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2
  have hF (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum)) (ht : t ∈ Analysis.FiniteDifferences.rectangularMomentumSlab) :
      ContDiffAt ℝ 3 F t :=
    Kernel.Regularity.c_contDiffAt e he g hg hs t (by
      have ht' : ‖t.1‖ ≤ 1/4 := ht
      linarith)
  have hFB (k : ℕ) (hk : k ≤ 3) (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum))
      (ht : t ∈ Analysis.FiniteDifferences.rectangularMomentumSlab) : ‖iteratedFDeriv ℝ k F t‖ ≤ M :=
    hB e he g hg hs k hk t ht
  constructor
  · intro q
    have h := Analysis.FiniteDifferences.norm_rectangular_momentum_q F M hM.le hF hFB P q hP
    have hEq : Analysis.FiniteDifferences.finiteDifference (P,((0 : Fock.Momentum),0))
        (Analysis.FiniteDifferences.finiteDifference ((0 : Fock.Momentum),(q,0)) F) 0 =
        ((Kernel.Regularity.psi e he g hg hs P q-Kernel.Regularity.psi e he g hg hs 0 q : ℝ) : ℂ) := by
      simp only [Analysis.FiniteDifferences.finiteDifference,F,Prod.mk_add_mk,Prod.fst_zero,Prod.snd_zero,zero_add,add_zero,Kernel.Regularity.psi,Kernel.Regularity.constant,
        Complex.ofReal_sub,Kernel.Regularity.c_ofReal_re]
    rw [hEq,Complex.norm_real,Real.norm_eq_abs] at h
    have hcoef : 2*A*M ≤ 4*A*M := by nlinarith [mul_nonneg hA.le hM.le]
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg P)) (Analysis.Measure.omega_nonneg q))
  · intro q r
    have h := Analysis.FiniteDifferences.norm_rectangular_momentum_qr F M hM.le hF hFB P q r hP
    have hEq : Analysis.FiniteDifferences.finiteDifference (P,((0 : Fock.Momentum),0))
        (Analysis.FiniteDifferences.finiteDifference ((0 : Fock.Momentum),(q,0))
          (Analysis.FiniteDifferences.finiteDifference ((0 : Fock.Momentum),(0,r)) F)) 0 =
        ((Kernel.Regularity.remainderKernel e he g hg hs P q r-Kernel.Regularity.remainderKernel e he g hg hs 0 q r : ℝ) : ℂ) := by
      simp only [Analysis.FiniteDifferences.finiteDifference,F,Prod.mk_add_mk,Prod.fst_zero,Prod.snd_zero,zero_add,add_zero,remainderKernel_double_difference,
        Complex.ofReal_sub,Complex.ofReal_add,Kernel.Regularity.c_ofReal_re]
      ring
    rw [hEq,Complex.norm_real,Real.norm_eq_abs] at h
    exact h

end WeakCoupling.Kernel.Cancellation
