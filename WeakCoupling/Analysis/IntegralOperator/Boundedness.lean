module

public import WeakCoupling.Analysis.IntegralOperator.KernelNullset
public import WeakCoupling.Analysis.IntegralOperator.KernelSymmetries

/-!
# Boundedness

Bounded integral operators dominated by a product of two L² functions, with their
pairing and symmetry properties.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Analysis.IntegralOperator

private theorem global (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume)
    (ha0 : ∀ q, 0 ≤ a q) (k : Fock.Momentum → Fock.Momentum → ℂ)
    (hk : Measurable (Function.uncurry k)) (M : ℝ)
    (hb : ∀ q r, ‖k q r‖ ≤ M*a q*a r) :
    ∃ K : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace,
      ‖K‖ ≤ M*‖ha.toLp a‖^2 ∧
      (∀ f, K f =ᵐ[volume] kernelRowIntegral k f) ∧
      ((∀ᵐ z : Fock.Momentum × Fock.Momentum ∂((volume : Measure Fock.Momentum).prod volume),
        k z.1 z.2 = (starRingEnd ℂ) (k z.2 z.1)) → K.adjoint = K) ∧
      ((∀ᵐ z : Fock.Momentum × Fock.Momentum ∂((volume : Measure Fock.Momentum).prod volume),
        (starRingEnd ℂ) (k z.1 z.2) = k z.1 z.2) →
        ∀ f, K (_root_.Fock.oneParticleConjugation f) = _root_.Fock.oneParticleConjugation (K f)) := by
  have hbabs (q r : Fock.Momentum) : ‖k q r‖ ≤ |M| * a q*a r :=
    (hb q r).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self M) (ha0 q)) (ha0 r))
  let K := kernelIntegralOperator a ha ha0 k hk |M| (abs_nonneg M) hbabs
  have hK : ‖K‖ ≤ |M| * ‖ha.toLp a‖^2 :=
    kernelIntegralOperator_norm_le a ha ha0 k hk |M| (abs_nonneg M) hbabs
  refine ⟨K,?_,kernelIntegralOperator_ae a ha ha0 k hk |M| (abs_nonneg M) hbabs,
    kernelIntegralOperator_adjoint a ha ha0 k hk |M| (abs_nonneg M) hbabs,
    kernelIntegralOperator_conjugation a ha ha0 k hk |M| (abs_nonneg M) hbabs⟩
  by_cases hM : 0 ≤ M
  · simpa only [abs_of_nonneg hM] using hK
  · have haZero := kernelNegativeMajorant_zero a k M (lt_of_not_ge hM) hb
    have hn : ‖ha.toLp a‖ = 0 := by
      have h := Lp.norm_toLp a ha
      simpa only [haZero,eLpNorm_zero,ENNReal.toReal_zero] using h
    simpa only [hn,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using hK

theorem bounded_integral_operator (a : Fock.Momentum → ℝ) (ha : MemLp a 2 volume)
    (ha0 : ∀ q, 0 ≤ a q) (k : Fock.Momentum → Fock.Momentum → ℂ)
    (hk : Measurable (Function.uncurry k)) (M : ℝ)
    (N : Set Fock.Momentum) (hN : volume N = 0)
    (hb : ∀ q ∉ N, ∀ r ∉ N, ‖k q r‖ ≤ M*a q*a r) :
    ∃ K : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace,
      ‖K‖ ≤ M*‖ha.toLp a‖^2 ∧
      (∀ f, K f =ᵐ[volume] kernelRowIntegral k f) ∧
      ((∀ᵐ z : Fock.Momentum × Fock.Momentum ∂((volume : Measure Fock.Momentum).prod volume),
        k z.1 z.2 = (starRingEnd ℂ) (k z.2 z.1)) → K.adjoint = K) ∧
      ((∀ᵐ z : Fock.Momentum × Fock.Momentum ∂((volume : Measure Fock.Momentum).prod volume),
        (starRingEnd ℂ) (k z.1 z.2) = k z.1 z.2) →
        ∀ f, K (_root_.Fock.oneParticleConjugation f) = _root_.Fock.oneParticleConjugation (K f)) := by
  classical
  obtain ⟨K,hK,hRow,hSym,hReal⟩ := global (kernelCleanMajorant N a)
    (kernelCleanMajorant_memLp N hN a ha) (kernelCleanMajorant_nonnegative N a ha0)
    (kernelCleanKernel N k) (kernelCleanKernel_measurable N k hk) M (kernelCleanKernel_bound N a k M hb)
  refine ⟨K,?_,?_,?_,?_⟩
  · simpa only [kernelCleanMajorant_norm N hN a ha] using hK
  · intro f
    exact (hRow f).trans (kernelCleanKernel_row_ae N hN k f)
  · intro hs
    apply hSym
    filter_upwards [hs] with z hz
    by_cases hn : z.1 ∈ kernelNullHull N ∨ z.2 ∈ kernelNullHull N
    · have hn' : z.2 ∈ kernelNullHull N ∨ z.1 ∈ kernelNullHull N := hn.symm
      simp only [kernelCleanKernel,ite_eq_left hn,ite_eq_left hn',map_zero]
    · have hn' : ¬(z.2 ∈ kernelNullHull N ∨ z.1 ∈ kernelNullHull N) := fun h => hn h.symm
      simpa only [kernelCleanKernel,ite_eq_right hn,ite_eq_right hn'] using hz
  · intro hr
    apply hReal
    filter_upwards [hr] with z hz
    unfold kernelCleanKernel
    split_ifs
    · exact map_zero _
    · exact hz

end WeakCoupling.Analysis.IntegralOperator
