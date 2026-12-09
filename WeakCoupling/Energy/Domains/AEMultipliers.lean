module

public import WeakCoupling.Energy.Domains.Multipliers

/-!
# Almost-everywhere invariant multipliers

A symbol that is permutation invariant almost everywhere admits a measurable invariant
representative. Changing the symbol on a null set preserves its maximal domain and
yields the density result without a pointwise invariance assumption.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Energy.Domains

def permutationGoodSet (n : ℕ) (a : Fock.Configuration n → ℝ) : Set (Fock.Configuration n) :=
  {k | ∀ τ : Equiv.Perm (Fin n), a (fun i => k (τ i)) = a k}

theorem permutationGoodSet_stable (n : ℕ) (a : Fock.Configuration n → ℝ)
    (σ : Equiv.Perm (Fin n)) (k : Fock.Configuration n)
    (hk : k ∈ permutationGoodSet n a) :
    (fun i => k (σ i)) ∈ permutationGoodSet n a := by
  intro τ
  have hc := hk (σ * τ)
  have hs := hk σ
  exact hc.trans hs.symm

theorem permutationGoodSet_permutation (n : ℕ) (a : Fock.Configuration n → ℝ)
    (σ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    (fun i => k (σ i)) ∈ permutationGoodSet n a ↔ k ∈ permutationGoodSet n a := by
  constructor
  · intro h
    have hi := permutationGoodSet_stable n a σ.symm (fun i => k (σ i)) h
    simpa only [Equiv.apply_symm_apply] using hi
  · exact permutationGoodSet_stable n a σ k

theorem permutationGoodSet_measurable (n : ℕ) (a : Fock.Configuration n → ℝ)
    (ha : Measurable a) : MeasurableSet (permutationGoodSet n a) := by
  have he : permutationGoodSet n a = ⋂ τ : Equiv.Perm (Fin n),
      {k | a (fun i => k (τ i)) = a k} := by
    ext k
    simp only [permutationGoodSet, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  apply MeasurableSet.iInter
  intro τ
  exact measurableSet_eq_fun (ha.comp (Measurable.of_eval (fun i => measurable_pi_apply (τ i)))) ha

def aeInvariantRepresentative (n : ℕ) (a : Fock.Configuration n → ℝ) :
    Fock.Configuration n → ℝ := (permutationGoodSet n a).indicator a

theorem aeInvariantRepresentative_measurable (n : ℕ) (a : Fock.Configuration n → ℝ)
    (ha : Measurable a) : Measurable (aeInvariantRepresentative n a) :=
  ha.indicator (permutationGoodSet_measurable n a ha)

theorem aeInvariantRepresentative_permutation (n : ℕ) (a : Fock.Configuration n → ℝ)
    (σ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    aeInvariantRepresentative n a (fun i => k (σ i)) = aeInvariantRepresentative n a k := by
  classical
  by_cases hk : k ∈ permutationGoodSet n a
  · have hs := (permutationGoodSet_permutation n a σ k).mpr hk
    simp only [aeInvariantRepresentative, Set.indicator_of_mem hk, Set.indicator_of_mem hs]
    exact hk σ
  · have hs := mt (permutationGoodSet_permutation n a σ k).mp hk
    simp only [aeInvariantRepresentative, Set.indicator_of_notMem hk, Set.indicator_of_notMem hs]

theorem aeInvariantRepresentative_ae (n : ℕ) (a : Fock.Configuration n → ℝ)
    (ha : ∀ τ : Equiv.Perm (Fin n),
      (fun k => a (fun i => k (τ i))) =ᵐ[Fock.sectorMeasure n] a) :
    aeInvariantRepresentative n a =ᵐ[Fock.sectorMeasure n] a := by
  filter_upwards [ae_all_iff.mpr ha] with k hk
  exact Set.indicator_of_mem hk a

theorem multiplier_domain_congr_ae
    (m t : ∀ n, Fock.Configuration n → ℝ)
    (he : ∀ n, m n =ᵐ[Fock.sectorMeasure n] t n) :
    (multiplier m).domain = (multiplier t).domain := by
  ext u
  rw [multiplier_domain_iff, multiplier_domain_iff]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,fun n => ?_⟩
    filter_upwards [hv n, he n] with k hk heq
    simpa only [heq] using hk
  · rintro ⟨v,hv⟩
    refine ⟨v,fun n => ?_⟩
    filter_upwards [hv n, he n] with k hk heq
    simpa only [heq] using hk

theorem multiplier_dense_of_ae_permutation
    (m : ∀ n, Fock.Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hp : ∀ n (τ : Equiv.Perm (Fin n)),
      (fun k => m n (fun i => k (τ i))) =ᵐ[Fock.sectorMeasure n] m n) :
    Dense ((multiplier m).domain : Set Fock.Space) := by
  let t := fun n => aeInvariantRepresentative n (m n)
  have htm : ∀ n, Measurable (t n) := fun n => aeInvariantRepresentative_measurable n (m n) (hm n)
  have htp : ∀ n (τ : Equiv.Perm (Fin n)) k, t n (fun i => k (τ i)) = t n k :=
    fun n τ k => aeInvariantRepresentative_permutation n (m n) τ k
  have he : (multiplier m).domain = (multiplier t).domain :=
    multiplier_domain_congr_ae m t (fun n => (aeInvariantRepresentative_ae n (m n) (hp n)).symm)
  rw [he]
  exact multiplier_dense t htm htp

end WeakCoupling.Energy.Domains
