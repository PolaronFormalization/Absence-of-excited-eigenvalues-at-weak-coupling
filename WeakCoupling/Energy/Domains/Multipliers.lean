module

public import WeakCoupling.Energy.Domains.Weights

/-!
# Real multiplication operators on Fock space

A real measurable sector symbol defines a maximal partially defined multiplication
operator. Its graph is closed, and permutation invariance supplies a dense weighted
subdomain; the free fiber operator is a particular case.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Energy.Domains

def physicalSectorMap (n : ℕ) : Fock.Space →L[ℂ] Fock.AmbientSector n :=
  (Energy.physicalSector n).toContinuousLinearMap.comp (lp.evalCLM ℂ Fock.Sector 2 n)

def multiplierGraph (m : ∀ n, Fock.Configuration n → ℝ) :
    Submodule ℂ (Fock.Space × Fock.Space) :=
  ⨅ n, ((MathPhys.L2.realMultiplier (H := ℂ) (m n) (Fock.sectorMeasure n)).graph).comap
    ((physicalSectorMap n).toLinearMap.prodMap (physicalSectorMap n).toLinearMap)

theorem multiplierGraph_iff (m : ∀ n, Fock.Configuration n → ℝ)
    (u v : Fock.Space) :
    (u,v) ∈ multiplierGraph m ↔
      ∀ n, (fun k => (m n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n (v n) := by
  simp only [multiplierGraph, Submodule.mem_iInf, Submodule.mem_comap]
  exact forall_congr' (fun n => realMultiplier_graph_ae_iff _ _ _)

theorem multiplierGraph_single_valued (m : ∀ n, Fock.Configuration n → ℝ)
    (p : Fock.Space × Fock.Space) (hp : p ∈ multiplierGraph m) (h0 : p.1 = 0) : p.2 = 0 := by
  have h := (multiplierGraph_iff m p.1 p.2).mp hp
  apply lp.ext
  funext n
  change p.2 n = (0 : Fock.Sector n)
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure n)
  have he : Energy.physicalSector n (p.1 n) = 0 := by rw [h0]; exact map_zero (Energy.physicalSector n)
  have hout : Energy.physicalSector n (0 : Fock.Sector n) = 0 := map_zero _
  have hn := h n
  rw [he] at hn
  rw [hout]
  filter_upwards [hn, hz] with k hk hz
  simp only [Pi.zero_apply] at hz
  rw [hz, smul_zero] at hk
  rw [hz]
  exact hk.symm

def multiplier (m : ∀ n, Fock.Configuration n → ℝ) :
    Fock.Space →ₗ.[ℂ] Fock.Space :=
  (multiplierGraph m).toLinearPMap

theorem multiplier_graph (m : ∀ n, Fock.Configuration n → ℝ) :
    (multiplier m).graph = multiplierGraph m :=
  Submodule.toLinearPMap_graph_eq _ (multiplierGraph_single_valued m)

theorem multiplier_graph_ae_iff (m : ∀ n, Fock.Configuration n → ℝ)
    (u v : Fock.Space) :
    (u,v) ∈ (multiplier m).graph ↔
      ∀ n, (fun k => (m n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n (v n) := by
  rw [multiplier_graph]
  exact multiplierGraph_iff m u v

theorem multiplier_domain_iff (m : ∀ n, Fock.Configuration n → ℝ) (u : Fock.Space) :
    u ∈ (multiplier m).domain ↔ ∃ v : Fock.Space,
      ∀ n, (fun k => (m n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n (v n) := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun v => multiplier_graph_ae_iff m u v)

theorem multiplier_closed (m : ∀ n, Fock.Configuration n → ℝ)
    (hm : ∀ n, Measurable (m n)) : (multiplier m).IsClosed := by
  change IsClosed ((multiplier m).graph : Set (Fock.Space × Fock.Space))
  have he : ((multiplier m).graph : Set (Fock.Space × Fock.Space)) =
      ⋂ n, (fun p : Fock.Space × Fock.Space =>
        (physicalSectorMap n p.1, physicalSectorMap n p.2)) ⁻¹'
          ((MathPhys.L2.realMultiplier (H := ℂ) (m n) (Fock.sectorMeasure n)).graph :
            Set (Fock.AmbientSector n × Fock.AmbientSector n)) := by
    ext p
    rcases p with ⟨u,v⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact (multiplier_graph_ae_iff m u v).trans
      (forall_congr' (fun n => (realMultiplier_graph_ae_iff _ _ _).symm))
  rw [he]
  apply isClosed_iInter
  intro n
  exact (MathPhys.L2.realMultiplier_closed (H := ℂ) (μ := Fock.sectorMeasure n) (hm n)).preimage
    (((physicalSectorMap n).continuous.comp continuous_fst).prodMk
      ((physicalSectorMap n).continuous.comp continuous_snd))

section SymmetricSymbols
variable (m : ∀ n, Fock.Configuration n → ℝ)
  (hm : ∀ n, Measurable (m n))
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)

def symbolWeight (n : ℕ) : Fock.Configuration n → ℝ :=
  Analysis.multiplierGraphWeight (m n)

include hm in
theorem symbolWeight_measurable (n : ℕ) : Measurable (symbolWeight m n) :=
  Analysis.multiplierGraphWeight_measurable (hm n)

theorem symbolWeight_lower (n : ℕ) (k : Fock.Configuration n) :
    1 ≤ symbolWeight m n k := Analysis.multiplierGraphWeight_lower (m n) k

include hp in
theorem symbolWeight_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    symbolWeight m n (fun i => k (τ i)) = symbolWeight m n k := by
  unfold symbolWeight Analysis.multiplierGraphWeight
  rw [hp n τ k]

def symbolGraph : Analysis.WeightedGraph Fock.Space Fock.Space :=
  weightedGraph (symbolWeight m) (symbolWeight_measurable m hm)
    (symbolWeight_lower m) (symbolWeight_permutation m hp)

def sectorNormalizedSymbol : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => Energy.normalizedFreeFunction (m 0 0) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => Energy.boundedSymmetricMultiplier (n+1) (Energy.normalizedFreeFunction ∘ m (n+1))
      (Energy.normalizedFreeFunction_measurable.comp (hm (n+1)))
      (fun k => Energy.normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg Energy.normalizedFreeFunction (hp (n+1) τ k))

theorem sectorNormalizedSymbol_norm (n : ℕ) : ‖sectorNormalizedSymbol m hm hp n‖ ≤ 1 := by
  cases n with
  | zero =>
    change ‖Energy.normalizedFreeFunction (m 0 0) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact Energy.normalizedFreeFunction_bound _
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_norm (n+1) (Energy.normalizedFreeFunction ∘ m (n+1))
      (Energy.normalizedFreeFunction_measurable.comp (hm (n+1))) zero_le_one
      (fun k => Energy.normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg Energy.normalizedFreeFunction (hp (n+1) τ k))

theorem sectorNormalizedSymbol_ae (n : ℕ) (u : Fock.Sector n) :
    (fun k => Energy.normalizedFreeFunction (m n k) • Energy.physicalSector n u k) =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n (sectorNormalizedSymbol m hm hp n u) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae u,
      Fock.vacuumEmbedding_ae (sectorNormalizedSymbol m hm hp 0 u)] with k hu hv
    change Energy.normalizedFreeFunction (m 0 k) * Fock.vacuumEmbedding u k =
      Fock.vacuumEmbedding (sectorNormalizedSymbol m hm hp 0 u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact Energy.boundedSymmetricMultiplier_ae (n+1) (Energy.normalizedFreeFunction ∘ m (n+1))
      (Energy.normalizedFreeFunction_measurable.comp (hm (n+1)))
      (fun k => Energy.normalizedFreeFunction_bound (m (n+1) k))
      (fun τ k => congrArg Energy.normalizedFreeFunction (hp (n+1) τ k)) u

def normalizedAction : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (sectorNormalizedSymbol m hm hp) zero_le_one (sectorNormalizedSymbol_norm m hm hp)

theorem multiplier_contains_graphWeight
    (u : (symbolGraph m hm hp).domain) :
    (u : Fock.Space) ∈ (multiplier m).domain := by
  obtain ⟨z,hz⟩ := (weightedDomain_iff (symbolWeight m)
    (symbolWeight_measurable m hm) (symbolWeight_lower m)
    (symbolWeight_permutation m hp) (u : Fock.Space)).mp u.property
  apply (multiplier m).mem_domain_of_mem_graph (y := normalizedAction m hm hp z)
  apply (multiplier_graph_ae_iff m _ _).mpr
  intro n
  change (fun k => (m n k : ℂ) • Energy.physicalSector n ((u : Fock.Space) n) k) =ᵐ[Fock.sectorMeasure n]
    Energy.physicalSector n (sectorNormalizedSymbol m hm hp n (z n))
  filter_upwards [hz n, sectorNormalizedSymbol_ae m hm hp n (z n)] with k hu hv
  simp only [smul_eq_mul] at hu hv
  rw [← hv, ← hu]
  have hne : symbolWeight m n k ≠ 0 :=
    ne_of_gt (zero_lt_one.trans_le (symbolWeight_lower m n k))
  have hn : Energy.normalizedFreeFunction (m n k) * (symbolWeight m n k : ℂ) = (m n k : ℂ) := by
    change ((m n k / symbolWeight m n k : ℝ) : ℂ) *
      (symbolWeight m n k : ℂ) = (m n k : ℂ)
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hne]
  rw [← mul_assoc, hn]
  simp only [smul_eq_mul]

include hm hp in
theorem multiplier_dense : Dense ((multiplier m).domain : Set Fock.Space) := by
  let G := symbolGraph m hm hp
  have hr : Set.range G.embedding = (G.domain : Set Fock.Space) := by
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact G.embedding_mem x
    · intro hu
      exact ⟨G.product ⟨u,hu⟩,G.embedding_product _⟩
  have hd := G.embedding_dense
  change Dense (Set.range G.embedding) at hd
  rw [hr] at hd
  have hsub : (G.domain : Set Fock.Space) ⊆ ((multiplier m).domain : Set Fock.Space) :=
    fun u hu => multiplier_contains_graphWeight m hm hp ⟨u,hu⟩
  exact hd.mono hsub

end SymmetricSymbols

/-- The earlier free construction is exactly this same maximal multiplication
operator, not a second domain or normalization. -/
theorem freeOperator_eq_fockRealMultiplier (P : Fock.Momentum) :
    Energy.freeOperator P = multiplier (Froehlich.Fiber.freeSymbol P) := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,v⟩ h
    exact (multiplier_graph_ae_iff _ u v).mpr ((freeOperator_graph_ae_iff P u v).mp h)
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,v⟩ h
    exact (freeOperator_graph_ae_iff P u v).mpr ((multiplier_graph_ae_iff _ u v).mp h)

end WeakCoupling.Energy.Domains
