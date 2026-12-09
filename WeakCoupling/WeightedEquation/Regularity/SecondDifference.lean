module

public import WeakCoupling.Kernel.Cancellation.Bounds
public import WeakCoupling.Kernel.Cancellation.QSliceRegularity
public import WeakCoupling.Analysis.Calculus.GeneralTaylor

/-!
# Second Difference

Two Taylor remainders cancel the derivative at zero. Quadratic vanishing of the weighted
solution from reflection symmetry and second-difference estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.WeightedEquation.Regularity

/-- Two Taylor remainders cancel the derivative at zero.
No differentiability under an integral is involved. -/
theorem real_symmetric_secondDifference_bound
    (F : Fock.Momentum → ℝ) (hF : ContDiff ℝ 2 F) (M : ℝ)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ M) (q : Fock.Momentum) :
    |F q+F (-q)-2*F 0| ≤ M*‖q‖^2 := by
  have hd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hp := Analysis.Calculus.norm_remainder_of_second_fderiv F 0 q M
    (fun _ _ => hd _) (fun _ _ => hdd _) (fun _ _ => hH _)
  have hm := Analysis.Calculus.norm_remainder_of_second_fderiv F 0 (-q) M
    (fun _ _ => hd _) (fun _ _ => hdd _) (fun _ _ => hH _)
  simp only [zero_add,Real.norm_eq_abs,norm_neg,map_neg] at hp hm
  have htriangle := abs_add_le (F q-F 0-fderiv ℝ F 0 q)
    (F (-q)-F 0+fderiv ℝ F 0 q)
  have heq : (F q-F 0-fderiv ℝ F 0 q)+(F (-q)-F 0+fderiv ℝ F 0 q) =
      F q+F (-q)-2*F 0 := by ring
  rw [heq] at htriangle
  have hm' : |F (-q)-F 0+fderiv ℝ F 0 q| ≤ M*‖q‖^2/2 := by
    simpa only [sub_neg_eq_add] using hm
  linarith

theorem remainderKernel_q_contDiff
    (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P r : Fock.Momentum) (hP : ‖P‖ < 1/3) :
    ContDiff ℝ 2 (fun q => Kernel.Regularity.remainderKernel e he g hg hs P q r) := by
  have hr := Kernel.Cancellation.realQSlice_contDiff e he g hg hs P r hP
  have hz := Kernel.Cancellation.realQSlice_contDiff e he g hg hs P 0 hP
  have h := ((hr.sub hz).sub
    (contDiff_const : ContDiff ℝ 3 (fun _ : Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P 0 r).re))).add
    (contDiff_const : ContDiff ℝ 3 (fun _ : Fock.Momentum => (Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re))
  have hfun : (fun q => Kernel.Cancellation.realQSlice e he g hg hs P r q-Kernel.Cancellation.realQSlice e he g hg hs P 0 q-
      (Kernel.Construction.thresholdKernelC e he g hg hs P 0 r).re+(Kernel.Construction.thresholdKernelC e he g hg hs P 0 0).re) =
      (fun q => Kernel.Regularity.remainderKernel e he g hg hs P q r) := by
    funext q
    exact (Kernel.Cancellation.remainderKernel_double_difference e he g hg hs P q r).symm
  have h' : ContDiff ℝ 3 (fun q => Kernel.Regularity.remainderKernel e he g hg hs P q r) := by
    simpa only [Pi.sub_def,Pi.add_def,hfun] using h
  exact h'.of_le (by norm_num)

/-- The source's symmetric remainder difference, uniformly before
coupling and the integration variable r. -/
theorem remainderKernel_zero_symmetricDifference_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q r : Fock.Momentum),
      |Kernel.Regularity.remainderKernel e he g hg hs 0 q r+Kernel.Regularity.remainderKernel e he g hg hs 0 (-q) r| ≤ C*‖q‖^2*Analysis.Measure.omega r := by
  obtain ⟨C,hC,hB⟩ := Kernel.Cancellation.remainderKernel_qDerivatives_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs q r
  have hH (x : Fock.Momentum) :
      ‖fderiv ℝ (fderiv ℝ (fun p => Kernel.Regularity.remainderKernel e he g hg hs 0 p r)) x‖ ≤ C*Analysis.Measure.omega r := by
    have h := hB e he g hg hs 0 x r (by simp)
    linarith [norm_nonneg (fderiv ℝ (fun p => Kernel.Regularity.remainderKernel e he g hg hs 0 p r) x)]
  have h := real_symmetric_secondDifference_bound (fun p => Kernel.Regularity.remainderKernel e he g hg hs 0 p r)
    (remainderKernel_q_contDiff e he g hg hs 0 r (by simp)) (C*Analysis.Measure.omega r) hH q
  simpa only [Kernel.Cancellation.remainderKernel_left_zero,mul_zero,zero_mul,sub_zero,mul_assoc,mul_comm,mul_left_comm] using h

end WeakCoupling.WeightedEquation.Regularity
