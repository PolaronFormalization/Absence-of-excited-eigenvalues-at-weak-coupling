module

public import WeakCoupling.Energy.Domains.Weights
public import WeakCoupling.Energy.Domains.FreeForm
public import WeakCoupling.Energy.Domains.Multipliers
public import WeakCoupling.Fock.Field.Domain

/-!
# A finite-particle core with bounded momenta

Particle-number cutoffs and bounds on each momentum coordinate define contractive
projections on Fock space. Their ranges form the bounded-momentum core, which lies in
the number graph domain and has an explicit sectorwise support characterization.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Core

def configurationBall (n : ℕ) (R : ℝ) : Set (Fock.Configuration n) :=
  {k | ∀ i, ‖k i‖ ≤ R}

theorem configurationBall_measurable (n : ℕ) (R : ℝ) : MeasurableSet (configurationBall n R) := by
  have he : configurationBall n R = ⋂ i : Fin n, {k : Fock.Configuration n | ‖k i‖ ≤ R} := by
    ext k
    simp only [configurationBall, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const)

theorem configurationBall_permutation (n : ℕ) (R : ℝ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) :
    (fun i => k (τ i)) ∈ configurationBall n R ↔ k ∈ configurationBall n R := by
  constructor
  · intro h i
    have hi := h (τ.symm i)
    simpa only [Equiv.apply_symm_apply] using hi
  · intro h i
    exact h (τ i)

def configurationIndicator (n : ℕ) (R : ℝ) : Fock.Configuration n → ℂ :=
  (configurationBall n R).indicator (fun _ => 1)

theorem configurationIndicator_measurable (n : ℕ) (R : ℝ) : Measurable (configurationIndicator n R) :=
  measurable_const.indicator (configurationBall_measurable n R)

theorem configurationIndicator_bound (n : ℕ) (R : ℝ) (k : Fock.Configuration n) :
    ‖configurationIndicator n R k‖ ≤ 1 := by
  by_cases h : k ∈ configurationBall n R <;> simp [configurationIndicator, h]

theorem configurationIndicator_permutation (n : ℕ) (R : ℝ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) :
    configurationIndicator n R (fun i => k (τ i)) = configurationIndicator n R k := by
  by_cases h : k ∈ configurationBall n R
  · have ht := (configurationBall_permutation n R τ k).mpr h
    simp [configurationIndicator, h, ht]
  · have ht : (fun i => k (τ i)) ∉ configurationBall n R :=
      fun ht => h ((configurationBall_permutation n R τ k).mp ht)
    simp [configurationIndicator, h, ht]

theorem configurationIndicator_zero (R : ℝ) (k : Fock.Configuration 0) :
    configurationIndicator 0 R k = 1 := by simp [configurationIndicator, configurationBall]

def sectorCutoff (R : ℝ) : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | n+1 => Energy.boundedSymmetricMultiplier (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R)

theorem sectorCutoff_norm (R : ℝ) (n : ℕ) : ‖sectorCutoff R n‖ ≤ 1 := by
  cases n with
  | zero =>
    change ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1
    exact le_of_eq ContinuousLinearMap.norm_id
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_norm (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) zero_le_one (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R)

theorem sectorCutoff_ae (R : ℝ) (n : ℕ) (u : Fock.Sector n) :
    (fun k => configurationIndicator n R k • Energy.physicalSector n u k) =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n (sectorCutoff R n u) := by
  cases n with
  | zero =>
    change ℂ at u
    filter_upwards [Fock.vacuumEmbedding_ae u,
      Fock.vacuumEmbedding_ae (sectorCutoff R 0 u)] with k hu hv
    change configurationIndicator 0 R k * Fock.vacuumEmbedding u k =
      Fock.vacuumEmbedding (sectorCutoff R 0 u) k
    rw [hu, hv, configurationIndicator_zero]
    change (1 : ℂ) * (u : ℂ) = (u : ℂ)
    exact one_mul _
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_ae (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R) u

def momentumCutoff (R : ℝ) : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (sectorCutoff R) zero_le_one (sectorCutoff_norm R)

def projection (M R : ℕ) : Fock.Space →L[ℂ] Fock.Space :=
  (_root_.Fock.cutoff M).comp (momentumCutoff (R : ℝ))

theorem projection_apply (M R n : ℕ) (u : Fock.Space) :
    projection M R u n = if n ≤ M then sectorCutoff (R : ℝ) n (u n) else 0 :=
  lp.truncation_apply Fock.Sector M (momentumCutoff (R : ℝ) u) n

theorem momentumCutoff_norm_le (R : ℝ) (u : Fock.Space) : ‖momentumCutoff R u‖ ≤ ‖u‖ := by
  have h := lp.diagonalMap_norm_le (sectorCutoff R) zero_le_one (sectorCutoff_norm R) u
  simpa only [momentumCutoff, one_mul] using h

theorem projection_norm_le (M R : ℕ) (u : Fock.Space) :
    ‖projection M R u‖ ≤ ‖u‖ :=
  (_root_.Fock.cutoff_norm_le M (momentumCutoff (R : ℝ) u)).trans (momentumCutoff_norm_le _ u)

theorem configurationBall_mono (n : ℕ) {R S : ℝ} (h : R ≤ S) :
    configurationBall n R ⊆ configurationBall n S := fun _ hk i => (hk i).trans h

theorem configurationIndicator_absorbs (n : ℕ) {R S : ℝ} (h : R ≤ S) (k : Fock.Configuration n) :
    configurationIndicator n S k * configurationIndicator n R k = configurationIndicator n R k := by
  by_cases hk : k ∈ configurationBall n R
  · have hs := configurationBall_mono n h hk
    simp [configurationIndicator, hk, hs]
  · simp [configurationIndicator, hk]

theorem sectorCutoff_absorbs {R S : ℝ} (h : R ≤ S) (n : ℕ) (u : Fock.Sector n) :
    sectorCutoff S n (sectorCutoff R n u) = sectorCutoff R n u := by
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  filter_upwards [sectorCutoff_ae S n (sectorCutoff R n u),
    sectorCutoff_ae R n u] with k hs hr
  simp only [smul_eq_mul] at hs hr
  calc
    _ = configurationIndicator n S k * Energy.physicalSector n (sectorCutoff R n u) k := hs.symm
    _ = configurationIndicator n S k * (configurationIndicator n R k * Energy.physicalSector n u k) := by rw [← hr]
    _ = (configurationIndicator n S k * configurationIndicator n R k) * Energy.physicalSector n u k :=
      (mul_assoc _ _ _).symm
    _ = configurationIndicator n R k * Energy.physicalSector n u k := by rw [configurationIndicator_absorbs n h k]
    _ = _ := hr

theorem projection_absorbs (M R N S : ℕ) (hM : M ≤ N) (hR : R ≤ S)
    (u : Fock.Space) :
    projection N S (projection M R u) = projection M R u := by
  apply lp.ext
  funext n
  simp only [projection_apply]
  by_cases hn : n ≤ M
  · have hn' : n ≤ N := hn.trans hM
    simp only [ite_eq_left hn, ite_eq_left hn']
    exact sectorCutoff_absorbs (by exact_mod_cast hR) n (u n)
  · by_cases hn' : n ≤ N
    · simp only [ite_eq_left hn', ite_eq_right hn, map_zero]
    · simp only [ite_eq_right hn', ite_eq_right hn]

theorem projection_idempotent (M R : ℕ) (u : Fock.Space) :
    projection M R (projection M R u) = projection M R u :=
  projection_absorbs M R M R le_rfl le_rfl u

/-- Exactly the union of the source's positive integer cutoff ranges. -/
def domain : Submodule ℂ Fock.Space where
  carrier := {u | ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧ projection M R u = u}
  zero_mem' := ⟨1,1,le_rfl,le_rfl,map_zero _⟩
  add_mem' := by
    rintro u v ⟨M,R,hM,hR,hu⟩ ⟨N,S,hN,hS,hv⟩
    refine ⟨max M N,max R S,hM.trans (le_max_left _ _),hR.trans (le_max_left _ _),?_⟩
    have hU := projection_absorbs M R (max M N) (max R S)
      (le_max_left _ _) (le_max_left _ _) u
    have hV := projection_absorbs N S (max M N) (max R S)
      (le_max_right _ _) (le_max_right _ _) v
    rw [hu] at hU
    rw [hv] at hV
    rw [map_add, hU, hV]
  smul_mem' := by
    rintro c u ⟨M,R,hM,hR,hu⟩
    refine ⟨M,R,hM,hR,?_⟩
    rw [map_smul, hu]

theorem domain_mem_iff_range (u : Fock.Space) :
    u ∈ domain ↔
      ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧ u ∈ Set.range (projection M R) := by
  constructor
  · rintro ⟨M,R,hM,hR,hu⟩
    exact ⟨M,R,hM,hR,u,hu⟩
  · rintro ⟨M,R,hM,hR,v,hv⟩
    refine ⟨M,R,hM,hR,?_⟩
    have h := projection_idempotent M R v
    rwa [hv] at h

theorem domain_le_finiteSector :
    domain ≤ Analysis.HilbertSum.finiteSectorDomain Fock.Sector := by
  intro u hu
  obtain ⟨M,R,hM,hR,hfix⟩ := hu
  rw [← hfix]
  exact Analysis.HilbertSum.sectorCutoff_mem_finiteSectorDomain Fock.Sector M (momentumCutoff (R : ℝ) u)

theorem domain_le_numberGraph : domain ≤ Fock.numberFormGraph.domain := by
  intro u hu
  exact Analysis.HilbertSum.finiteSectorDomain_le Fock.Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))
    (domain_le_finiteSector hu)

/-- Algebraic core lift with the true number graph norm. It is not asserted
continuous for the ambient norm on the unbounded union of cutoff ranges. -/
def numberLift : domain →ₗ[ℂ] Fock.NumberFormSpace :=
  Fock.numberFormGraph.product.comp (Submodule.inclusion domain_le_numberGraph)

theorem numberLift_embedding (u : domain) :
    Fock.numberFormEmbedding (numberLift u) = (u : Fock.Space) :=
  Fock.numberFormGraph.embedding_product (Submodule.inclusion domain_le_numberGraph u)

theorem domain_support (u : domain) :
    ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧
      (∀ n : ℕ, M < n → (u : Fock.Space) n = 0) ∧
      (∀ n : ℕ, ∀ᵐ k ∂Fock.sectorMeasure n,
        k ∉ configurationBall n (R : ℝ) → Energy.physicalSector n ((u : Fock.Space) n) k = 0) := by
  obtain ⟨M,R,hM,hR,hfix⟩ := u.property
  have hfinite : ∀ n : ℕ, M < n → (u : Fock.Space) n = 0 := by
    intro n hn
    have he := congrArg (fun v : Fock.Space => v n) hfix
    rw [projection_apply, ite_eq_right (not_le.mpr hn)] at he
    exact he.symm
  refine ⟨M,R,hM,hR,hfinite,?_⟩
  intro n
  by_cases hn : n ≤ M
  · have he := congrArg (fun v : Fock.Space => v n) hfix
    rw [projection_apply, ite_eq_left hn] at he
    have hs := sectorCutoff_ae (R : ℝ) n ((u : Fock.Space) n)
    rw [he] at hs
    filter_upwards [hs] with k hk
    intro hout
    have hi : configurationIndicator n (R : ℝ) k = 0 := by simp [configurationIndicator, hout]
    rw [hi, zero_smul] at hk
    exact hk.symm
  · have hu := hfinite n (lt_of_not_ge hn)
    have he : Energy.physicalSector n ((u : Fock.Space) n) = 0 := by rw [hu, map_zero]
    rw [he]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)] with k hk
    intro _
    simpa only [Pi.zero_apply] using hk

theorem domain_mem_of_support (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (u : Fock.Space) (hfinite : ∀ n : ℕ, M < n → u n = 0)
    (hsupport : ∀ n : ℕ, ∀ᵐ k ∂Fock.sectorMeasure n,
      k ∉ configurationBall n (R : ℝ) → Energy.physicalSector n (u n) k = 0) :
    u ∈ domain := by
  refine ⟨M,R,hM,hR,?_⟩
  apply lp.ext
  funext n
  rw [projection_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    apply (Energy.physicalSector n).injective
    apply Lp.ext
    filter_upwards [sectorCutoff_ae (R : ℝ) n (u n), hsupport n] with k hk hs
    by_cases hmem : k ∈ configurationBall n (R : ℝ)
    · have hi : configurationIndicator n (R : ℝ) k = 1 := by simp [configurationIndicator, hmem]
      simpa only [hi, one_smul] using hk.symm
    · have hi : configurationIndicator n (R : ℝ) k = 0 := by simp [configurationIndicator, hmem]
      rw [hi, zero_smul] at hk
      exact hk.symm.trans (hs hmem).symm
  · rw [ite_eq_right hn]
    exact (hfinite n (lt_of_not_ge hn)).symm

end WeakCoupling.Fock.Core
