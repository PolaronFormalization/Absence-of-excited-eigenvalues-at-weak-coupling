module

public import WeakCoupling.Analysis.IntegralOperator.KernelOperator

/-!
# Kernel Nullset

Fixed null sets are removed by a measurable null hull, without changing any original
row almost everywhere or the L² majorant norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped Classical
namespace WeakCoupling.Analysis.IntegralOperator

def kernelNullHull (N : Set Fock.Momentum) : Set Fock.Momentum := toMeasurable volume N

def kernelCleanMajorant (N : Set Fock.Momentum) (a : Fock.Momentum → ℝ) (q : Fock.Momentum) : ℝ :=
  if q ∈ kernelNullHull N then 0 else a q

def kernelCleanKernel (N : Set Fock.Momentum) (k : Fock.Momentum → Fock.Momentum → ℂ)
    (q r : Fock.Momentum) : ℂ :=
  if q ∈ kernelNullHull N ∨ r ∈ kernelNullHull N then 0 else k q r

theorem kernelNullHull_ae_compl (N : Set Fock.Momentum) (hN : volume N = 0) :
    ∀ᵐ q ∂volume, q ∉ kernelNullHull N := by
  apply ae_iff.mpr
  simpa only [not_not,kernelNullHull,Set.ofPred_mem_eq,measure_toMeasurable] using hN

theorem kernelCleanMajorant_ae (N : Set Fock.Momentum) (hN : volume N = 0) (a : Fock.Momentum → ℝ) :
    kernelCleanMajorant N a =ᵐ[volume] a := by
  filter_upwards [kernelNullHull_ae_compl N hN] with q hq
  simp only [kernelCleanMajorant,ite_eq_right hq]

theorem kernelCleanMajorant_memLp (N : Set Fock.Momentum) (hN : volume N = 0)
    (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume) : MemLp (kernelCleanMajorant N a) 2 volume :=
  MemLp.ae_eq (kernelCleanMajorant_ae N hN a).symm ha

theorem kernelCleanMajorant_norm (N : Set Fock.Momentum) (hN : volume N = 0)
    (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume) :
    ‖(kernelCleanMajorant_memLp N hN a ha).toLp (kernelCleanMajorant N a)‖ = ‖ha.toLp a‖ := by
  rw [MemLp.toLp_congr _ _ (kernelCleanMajorant_ae N hN a)]

theorem kernelCleanMajorant_nonnegative (N : Set Fock.Momentum) (a : Fock.Momentum → ℝ)
    (ha0 : ∀ q, 0 ≤ a q) (q : Fock.Momentum) : 0 ≤ kernelCleanMajorant N a q := by
  unfold kernelCleanMajorant
  split_ifs
  · exact le_rfl
  · exact ha0 q

theorem kernelCleanKernel_measurable (N : Set Fock.Momentum) (k : Fock.Momentum → Fock.Momentum → ℂ)
    (hk : Measurable (Function.uncurry k)) : Measurable (Function.uncurry (kernelCleanKernel N k)) := by
  change Measurable (fun z : Fock.Momentum × Fock.Momentum =>
    if z.1 ∈ toMeasurable volume N ∨ z.2 ∈ toMeasurable volume N then (0 : ℂ) else k z.1 z.2)
  apply Measurable.ite
    (((measurableSet_toMeasurable volume N).preimage measurable_fst).union
      ((measurableSet_toMeasurable volume N).preimage measurable_snd)) measurable_const hk

theorem kernelCleanKernel_bound (N : Set Fock.Momentum) (a : Fock.Momentum → ℝ)
    (k : Fock.Momentum → Fock.Momentum → ℂ) (M : ℝ)
    (hb : ∀ q ∉ N, ∀ r ∉ N, ‖k q r‖ ≤ M*a q*a r) (q r : Fock.Momentum) :
    ‖kernelCleanKernel N k q r‖ ≤ M*kernelCleanMajorant N a q*kernelCleanMajorant N a r := by
  by_cases hq : q ∈ kernelNullHull N
  · simp only [kernelCleanKernel,kernelCleanMajorant,ite_eq_left hq,ite_eq_left (Or.inl hq),mul_zero,zero_mul,norm_zero,le_refl]
  · by_cases hr : r ∈ kernelNullHull N
    · simp only [kernelCleanKernel,kernelCleanMajorant,ite_eq_left hr,ite_eq_right hq,ite_eq_left (Or.inr hr),mul_zero,norm_zero,le_refl]
    · simp only [kernelCleanKernel,kernelCleanMajorant,ite_eq_right hq,ite_eq_right hr,ite_eq_right (not_or.mpr ⟨hq,hr⟩)]
      exact hb q (fun h => hq (subset_toMeasurable volume N h)) r
        (fun h => hr (subset_toMeasurable volume N h))

theorem kernelCleanKernel_row_ae (N : Set Fock.Momentum) (hN : volume N = 0)
    (k : Fock.Momentum → Fock.Momentum → ℂ) (f : Fock.OneParticleSpace) :
    kernelRowIntegral (kernelCleanKernel N k) f =ᵐ[volume] kernelRowIntegral k f := by
  filter_upwards [kernelNullHull_ae_compl N hN] with q hq
  apply integral_congr_ae
  filter_upwards [kernelNullHull_ae_compl N hN] with r hr
  simp only [kernelCleanKernel,ite_eq_right (not_or.mpr ⟨hq,hr⟩)]

theorem kernelNegativeMajorant_zero (a : Fock.Momentum → ℝ) (k : Fock.Momentum → Fock.Momentum → ℂ)
    (M : ℝ) (hM : M < 0) (hb : ∀ q r, ‖k q r‖ ≤ M*a q*a r) : a = 0 := by
  funext q
  have h := (norm_nonneg (k q q)).trans (hb q q)
  have hs : a q^2 = 0 := by nlinarith [sq_nonneg (a q)]
  simpa only [Pi.zero_apply] using (sq_eq_zero_iff.mp hs)

end WeakCoupling.Analysis.IntegralOperator
