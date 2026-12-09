module

public import WeakCoupling.Kernel.Cancellation.QRSliceRegularity

/-!
# Q Slice Regularity

Cancellation estimates for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

def kernelQSection : Fock.Momentum →L[ℝ] Fock.Momentum × Fock.Momentum :=
  (ContinuousLinearMap.id ℝ Fock.Momentum).prod (0 : Fock.Momentum →L[ℝ] Fock.Momentum)

theorem kernelQSection_affine (r q : Fock.Momentum) : ((0 : Fock.Momentum),r)+kernelQSection q = (q,r) := by
  apply Prod.ext
  · change 0+q=q; exact zero_add q
  · change r+0=r; exact add_zero r

theorem kernelQSection_norm : ‖kernelQSection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro q
  change ‖(q,(0 : Fock.Momentum))‖ ≤ 1*‖q‖
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg q),one_mul,le_refl]

def realQSlice (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P r q : Fock.Momentum) : ℝ :=
  realQRSlice e he g hg hs P (q,r)

theorem realQSlice_contDiff (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P r : Fock.Momentum) (hP : ‖P‖ < 1/3) :
    ContDiff ℝ 3 (realQSlice e he g hg hs P r) := by
  have h := (realQRSlice_contDiff e he g hg hs P hP).comp
    (contDiff_id.prodMk (contDiff_const : ContDiff ℝ 3 (fun _ : Fock.Momentum => r)))
  simpa only [Function.comp_def,id_eq,realQSlice] using! h

theorem realQSlice_iterated_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ∀ k ≤ 3,∀ r q : Fock.Momentum,
      ‖iteratedFDeriv ℝ k (realQSlice e he g hg hs P r) q‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := realQRSlice_iterated_uniform
  refine ⟨C,hC,?_⟩
  intro e he g hg hs P hP k hk r q
  let F := realQRSlice e he g hg hs P
  have hF : ContDiff ℝ 3 F := realQRSlice_contDiff e he g hg hs P (by linarith)
  have hn := Analysis.Calculus.iteratedFDeriv_comp_affine_norm_le_at ((0 : Fock.Momentum),r) kernelQSection F k q
    (hF.of_le (by exact_mod_cast hk)).contDiffAt
  have hpoint : ‖iteratedFDeriv ℝ k F (((0 : Fock.Momentum),r)+kernelQSection q)‖ ≤ C := by
    rw [kernelQSection_affine]
    exact hB e he g hg hs P hP k hk (q,r)
  have hpow : ‖kernelQSection‖^k ≤ 1 := pow_le_one₀ (norm_nonneg _) kernelQSection_norm
  have hf : (fun z => F (((0 : Fock.Momentum),r)+kernelQSection z)) = realQSlice e he g hg hs P r := by
    funext z
    rw [kernelQSection_affine]
    rfl
  rw [hf] at hn
  exact hn.trans ((mul_le_mul hpoint hpow (pow_nonneg (norm_nonneg _) k) hC.le).trans_eq (mul_one _))

end WeakCoupling.Kernel.Cancellation
