module

public import WeakCoupling.Kernel.Cancellation.ConstantRegularity
public import WeakCoupling.Kernel.Regularity.KernelReflection
public import WeakCoupling.Analysis.FiniteDifferences.Local

/-!
# Constant Quadratic

Cancellation estimates for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

theorem constant_quadratic_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
      |Kernel.Regularity.constant e he g hg hs P-Kernel.Regularity.constant e he g hg hs 0| ≤ C*‖P‖^2 := by
  obtain ⟨C,hC,hB⟩ := constant_iterated_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs P hP
  have hsegment (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖t • P‖ ≤ 1/4 := by
    have hnorm : ‖t • P‖ ≤ ‖P‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      nlinarith [norm_nonneg P,ht.2]
    exact hnorm.trans hP
  have hAt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 3 (Kernel.Regularity.constant e he g hg hs) (t • P) :=
    constant_contDiffAt e he g hg hs _ (by linarith [hsegment t ht])
  have hH (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℝ (fderiv ℝ (Kernel.Regularity.constant e he g hg hs)) (t • P)‖ ≤ C := by
    have h := hB e he g hg hs 2 (by norm_num) (t • P) (hsegment t ht)
    rw [←norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h
    exact h
  have hquad := Analysis.FiniteDifferences.even_norm_sub_le_quadratic_on_segment (Kernel.Regularity.constant e he g hg hs)
    (Kernel.Regularity.constant_even e he g hg hs) P C
    ((constant_contDiffAt e he g hg hs 0 (by simp)).differentiableAt (by norm_num))
    (fun t ht => (hAt t ht).differentiableAt (by norm_num))
    (fun t ht => ((hAt t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)) hH
  have hnonneg : 0 ≤ C*‖P‖^2 := mul_nonneg hC.le (sq_nonneg _)
  exact hquad.trans (by linarith)

end WeakCoupling.Kernel.Cancellation
