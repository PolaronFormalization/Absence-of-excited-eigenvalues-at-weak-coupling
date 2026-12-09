module

public import WeakCoupling.Fock.Core.Basic

/-!
# Multiplication on the bounded-momentum core

Uniformly bounded permutation-invariant symbols define bounded sectorwise Fock maps.
Truncating a locally bounded symbol then proves existence of its multiplication graph on
core vectors and preservation of the core by its action.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Core

section BoundedSymbols
variable (m : ∀ n, Fock.Configuration n → ℝ)
  (hm : ∀ n, Measurable (m n)) (C : ℝ) (hC : 0 ≤ C)
  (hb : ∀ n k, |m n k| ≤ C)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)

def boundedSectorMultiplier : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => (m 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => Energy.boundedSymmetricMultiplier (C := C) (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1)))
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k))

include hC in
theorem boundedSectorMultiplier_norm (n : ℕ) : ‖boundedSectorMultiplier m hm C hb hp n‖ ≤ C := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro z
    change ‖(m 0 0 : ℂ) • z‖ ≤ C * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb 0 0) (norm_nonneg z)
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_norm (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1))) hC
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k))

def boundedMultiplier : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (boundedSectorMultiplier m hm C hb hp) hC
    (boundedSectorMultiplier_norm m hm C hC hb hp)

theorem boundedSectorMultiplier_ae (n : ℕ) (u : Fock.Sector n) :
    (fun k => (m n k : ℂ) • Energy.physicalSector n u k) =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n (boundedSectorMultiplier m hm C hb hp n u) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae u,
      Fock.vacuumEmbedding_ae (boundedSectorMultiplier m hm C hb hp 0 u)] with k hu hv
    change (m 0 k : ℂ) • Fock.vacuumEmbedding u k =
      Fock.vacuumEmbedding (boundedSectorMultiplier m hm C hb hp 0 u) k
    rw [hu,hv,show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_ae (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1)))
      (C := C) (fun k => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k)) u

theorem boundedMultiplier_ae (u : Fock.Space) (n : ℕ) :
    (fun k => (m n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n (boundedMultiplier m hm C hC hb hp u n) := by
  exact boundedSectorMultiplier_ae m hm C hb hp n (u n)

theorem boundedMultiplier_graph (u : Fock.Space) :
    (u,boundedMultiplier m hm C hC hb hp u) ∈ (Energy.Domains.multiplier m).graph :=
  (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr (boundedMultiplier_ae m hm C hC hb hp u)

end BoundedSymbols

def cutoffSymbol (m : ∀ n, Fock.Configuration n → ℝ) (M R : ℕ)
    (n : ℕ) (k : Fock.Configuration n) : ℝ := by
  classical
  exact if n ≤ M then if k ∈ configurationBall n (R : ℝ) then m n k else 0 else 0

theorem cutoffSymbol_measurable (m : ∀ n, Fock.Configuration n → ℝ)
    (hm : ∀ n, Measurable (m n)) (M R n : ℕ) : Measurable (cutoffSymbol m M R n) := by
  classical
  unfold cutoffSymbol
  split_ifs with hn
  · exact Measurable.ite (configurationBall_measurable n (R : ℝ)) (hm n) measurable_const
  · exact measurable_const

theorem cutoffSymbol_permutation (m : ∀ n, Fock.Configuration n → ℝ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (M R n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    cutoffSymbol m M R n (fun i => k (τ i)) = cutoffSymbol m M R n k := by
  classical
  simp only [cutoffSymbol, configurationBall_permutation, hp]

theorem cutoffSymbol_bound (m : ∀ n, Fock.Configuration n → ℝ) (M R : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, n ≤ M → ∀ k ∈ configurationBall n (R : ℝ), |m n k| ≤ C) :
    ∀ n k, |cutoffSymbol m M R n k| ≤ C := by
  classical
  intro n k
  unfold cutoffSymbol
  split_ifs with hn hk
  · exact hb n hn k hk
  · simpa only [abs_zero] using hC
  · simpa only [abs_zero] using hC

theorem multiplier_mem (m : ∀ n, Fock.Configuration n → ℝ)
    (u : domain) (v : Fock.Space)
    (hg : ((u : Fock.Space),v) ∈ (Energy.Domains.multiplier m).graph) : v ∈ domain := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := domain_support u
  have ha := (Energy.Domains.multiplier_graph_ae_iff m _ _).mp hg
  apply domain_mem_of_support M R hM hR
  · intro n hn
    apply (Energy.physicalSector n).injective
    rw [map_zero]
    apply Lp.ext
    have hz : Energy.physicalSector n ((u : Fock.Space) n) = 0 := by rw [hfinite n hn, map_zero]
    have h := ha n
    rw [hz] at h
    filter_upwards [h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with k hk hzero
    simp only [Pi.zero_apply] at hzero
    rw [hzero, smul_zero] at hk
    simpa only [Pi.zero_apply] using hk.symm.trans hzero.symm
  · intro n
    filter_upwards [ha n, hsupport n] with k hk hs
    intro hout
    rw [← hk, hs hout, smul_zero]

theorem multiplier_graph_exists (m : ∀ n, Fock.Configuration n → ℝ)
    (hm : ∀ n, Measurable (m n))
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (hloc : ∀ M R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, n ≤ M → ∀ k ∈ configurationBall n (R : ℝ), |m n k| ≤ C)
    (u : domain) :
    ∃ v : Fock.Space, v ∈ domain ∧
      ((u : Fock.Space),v) ∈ (Energy.Domains.multiplier m).graph := by
  classical
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := domain_support u
  obtain ⟨C,hC,hbound⟩ := hloc M R
  let mc := cutoffSymbol m M R
  have hmc := cutoffSymbol_measurable m hm M R
  have hbc := cutoffSymbol_bound m M R C hC hbound
  have hpc := cutoffSymbol_permutation m hp M R
  let v := boundedMultiplier mc hmc C hC hbc hpc (u : Fock.Space)
  have hg : ((u : Fock.Space),v) ∈ (Energy.Domains.multiplier m).graph := by
    apply (Energy.Domains.multiplier_graph_ae_iff m _ _).mpr
    intro n
    have ha := boundedMultiplier_ae mc hmc C hC hbc hpc (u : Fock.Space) n
    by_cases hn : n ≤ M
    · filter_upwards [ha, hsupport n] with k hk hs
      rw [← hk]
      by_cases hball : k ∈ configurationBall n (R : ℝ)
      · simp only [mc, cutoffSymbol, ite_eq_left hn, ite_eq_left hball]
      · rw [hs hball, smul_zero, smul_zero]
    · have hz : Energy.physicalSector n ((u : Fock.Space) n) = 0 := by
        rw [hfinite n (lt_of_not_ge hn), map_zero]
      rw [hz] at ha ⊢
      filter_upwards [ha, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with k hk hzero
      simp only [Pi.zero_apply] at hzero
      rw [hzero, smul_zero] at hk ⊢
      exact hk
  exact ⟨v,multiplier_mem m u v hg,hg⟩

end WeakCoupling.Fock.Core
