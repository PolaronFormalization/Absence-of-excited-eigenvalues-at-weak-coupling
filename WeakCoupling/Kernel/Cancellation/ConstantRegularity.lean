module

public import WeakCoupling.Kernel.Regularity.PhysicalDerivativeBounds
public import WeakCoupling.Kernel.Regularity.KernelDefinitions
public import WeakCoupling.Analysis.Calculus.LinearChainRule

/-!
# Constant Regularity

Cancellation estimates for the threshold kernels and their momentum differences.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Cancellation

def zeroSection : Fock.Momentum →L[ℝ] Fock.Momentum × (Fock.Momentum × Fock.Momentum) :=
  (ContinuousLinearMap.id ℝ Fock.Momentum).prod
    ((0 : Fock.Momentum →L[ℝ] Fock.Momentum).prod (0 : Fock.Momentum →L[ℝ] Fock.Momentum))

theorem zeroSection_apply (P : Fock.Momentum) : zeroSection P = (P,(0,0)) := rfl

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem constant_contDiffAt (P : Fock.Momentum) (hP : ‖P‖ < 1/3) :
    ContDiffAt ℝ 3 (Kernel.Regularity.constant e he g hg hs) P := by
  have hF := Kernel.Regularity.c_contDiffAt e he g hg hs (zeroSection P) hP
  have h := Complex.reCLM.contDiff.contDiffAt.comp P (hF.comp P zeroSection.contDiff.contDiffAt)
  simpa only [Function.comp_def,zeroSection_apply,Complex.reCLM_apply,Kernel.Regularity.constant] using! h

theorem constant_iterated_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3)
      (P : Fock.Momentum), ‖P‖ ≤ 1/4 →
      ‖iteratedFDeriv ℝ k (Kernel.Regularity.constant e he g hg hs) P‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := Kernel.Regularity.c_product_iterated_uniform
  let L := zeroSection
  let A := (1+‖L‖)^3
  let M := 1+‖Complex.reCLM‖
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨C*A*M,by positivity,?_⟩
  intro e he g hg hs k hk P hP
  let F := fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2
  have hAt : ContDiffAt ℝ k F (L P) :=
    (Kernel.Regularity.c_contDiffAt e he g hg hs (L P) (by change ‖P‖ < 1/3; linarith)).of_le (by exact_mod_cast hk)
  have hpre := Analysis.Calculus.iteratedFDeriv_comp_linear_norm_le_at L F k P hAt
  have hp : ‖L‖^k ≤ A := by
    dsimp [A]
    interval_cases k <;> norm_num <;>
      nlinarith [norm_nonneg L,sq_nonneg ‖L‖,pow_nonneg (norm_nonneg L) 3]
  have hFN : ‖iteratedFDeriv ℝ k F (L P)‖ ≤ C := hB e he g hg hs k hk (L P) hP
  have hpreN : ‖iteratedFDeriv ℝ k (F ∘ L) P‖ ≤ C*A :=
    hpre.trans (mul_le_mul hFN hp (pow_nonneg (norm_nonneg L) k) hC.le)
  have hpost := Complex.reCLM.norm_iteratedFDeriv_comp_left (x := P)
    (hAt.comp P L.contDiff.contDiffAt) (n := k) le_rfl
  have hf : Complex.reCLM ∘ (F ∘ L) = Kernel.Regularity.constant e he g hg hs := by
    funext p
    rfl
  have hpost' : ‖iteratedFDeriv ℝ k (Kernel.Regularity.constant e he g hg hs) P‖ ≤
      ‖Complex.reCLM‖*‖iteratedFDeriv ℝ k (F ∘ L) P‖ := by
    simpa only [hf] using! hpost
  refine hpost'.trans ((mul_le_mul_of_nonneg_left hpreN (norm_nonneg Complex.reCLM)).trans ?_)
  have hNM : ‖Complex.reCLM‖ ≤ M := by dsimp [M]; linarith
  simpa only [mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_right hNM (mul_nonneg hC.le hA.le)

end WeakCoupling.Kernel.Cancellation
