module

public import WeakCoupling.Kernel.Cancellation.QRSliceRegularity
public import WeakCoupling.Kernel.Cancellation.Vanishing
public import WeakCoupling.Analysis.FiniteDifferences.VariableDifferences
public import WeakCoupling.Analysis.Measure.SingularWeights

/-!
# Remainder Bound

Cancellation estimates for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

theorem remainderKernel_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P q r : Fock.Momentum), ‖P‖ ≤ 1/4 →
      |Kernel.Regularity.remainderKernel e he g hg hs P q r| ≤ C*Analysis.Measure.omega q*Analysis.Measure.omega r := by
  obtain ⟨M,hM,hB⟩ := realQRSlice_iterated_uniform
  refine ⟨4*M,by positivity,?_⟩
  intro e he g hg hs P q r hP
  let F := realQRSlice e he g hg hs P
  let v : Fin 2 → Fock.Momentum × Fock.Momentum := ![(q,0),(0,r)]
  have hF : ContDiff ℝ 3 F := realQRSlice_contDiff e he g hg hs P (by linarith)
  have hJet (A : List (Fin 2)) (hA : A.Nodup)
      (_hmem : ∀ i ∈ A,i ∈ ([0,1] : List (Fin 2))) (x : Fock.Momentum × Fock.Momentum) :
      ‖Analysis.FiniteDifferences.mixedDirectionalDerivative v F A x‖ ≤ M*(A.map (fun i => ‖v i‖)).prod := by
    have hcard := Finset.card_le_card (Finset.subset_univ A.toFinset)
    have hlen : A.length ≤ 3 := by
      rw [List.toFinset_card_of_nodup hA] at hcard
      norm_num only [Finset.card_univ,Fintype.card_fin] at hcard
      omega
    have hN : ‖iteratedFDeriv ℝ A.length F x‖ ≤ M := hB e he g hg hs P hP A.length hlen x
    unfold Analysis.FiniteDifferences.mixedDirectionalDerivative
    calc
      _ ≤ ‖iteratedFDeriv ℝ A.length F x‖*∏ j,‖Analysis.FiniteDifferences.listDirections v A j‖ :=
        (iteratedFDeriv ℝ A.length F x).le_opNorm _
      _ ≤ M*∏ j,‖Analysis.FiniteDifferences.listDirections v A j‖ := mul_le_mul_of_nonneg_right hN
        (Finset.prod_nonneg (fun j _ => norm_nonneg _))
      _ = _ := by rw [Analysis.FiniteDifferences.prod_norm_listDirections]
  have h := Analysis.FiniteDifferences.norm_iteratedFiniteDifference_of_mixedDerivatives_norm v F 3 hF
    ([0,1] : List (Fin 2)) (by decide) (by norm_num) M hM.le hJet (0 : Fock.Momentum × Fock.Momentum)
  have hEq : Analysis.FiniteDifferences.iteratedFiniteDifference v ([0,1] : List (Fin 2)) F 0 =
      Kernel.Regularity.remainderKernel e he g hg hs P q r := by
    simp [Analysis.FiniteDifferences.iteratedFiniteDifference,Analysis.FiniteDifferences.finiteDifference,v,F,realQRSlice,remainderKernel_double_difference]; ring
  rw [hEq] at h
  have hv0 : ‖v 0‖ = ‖q‖ := by simp [v,Prod.norm_def]
  have hv1 : ‖v 1‖ = ‖r‖ := by simp [v,Prod.norm_def]
  norm_num only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    hv0,hv1,mul_one,Real.norm_eq_abs] at h
  simpa only [Analysis.Measure.omega,mul_assoc] using h

end WeakCoupling.Kernel.Cancellation
