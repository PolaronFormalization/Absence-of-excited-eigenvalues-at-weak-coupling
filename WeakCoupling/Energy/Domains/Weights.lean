module

public import WeakCoupling.Energy.Domains.Basic

/-!
# Permutation-invariant weighted Fock domains

Positive permutation-invariant weights define complete physical domains on the symmetric
sectors and their Fock sum. The multiplication graph, norms, inner products, and dense
continuous inclusion are described sector by sector.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Energy.Domains

def scalarWeightGraph (c : ℝ) (hc : 1 ≤ c) : Analysis.WeightedGraph ℂ ℂ where
  domain := ⊤
  embedding := ((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  embedding_injective := by
    intro x y h
    change ((c⁻¹ : ℝ) : ℂ) * x = ((c⁻¹ : ℝ) : ℂ) * y at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
      (ne_of_gt (zero_lt_one.trans_le hc)))) h
  embedding_norm_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖((c⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hc))]
    exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hc) (norm_nonneg z)
  embedding_dense := by
    apply Function.Surjective.denseRange
    intro z
    refine ⟨(c : ℂ) * z, ?_⟩
    change ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp
  product :=
    { toFun := fun z => (c : ℂ) * (z : ℂ)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [smul_eq_mul]; ring }
  embedding_mem := fun _ => Submodule.mem_top
  product_embedding := by
    intro z
    change (c : ℂ) * (((c⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp
  embedding_product := by
    intro z
    change ((c⁻¹ : ℝ) : ℂ) * ((c : ℂ) * (z : ℂ)) = (z : ℂ)
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hc))]
    simp

section ArbitraryWeights
variable (w : ∀ n, Fock.Configuration n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)

include hp in
theorem weightInvariant (n : ℕ) : Analysis.WeightInvariant (Fock.symmetricSector n) (hw n) (hw1 n) :=
  Analysis.weightInvariant_of_functional (hw1 n)
    (Energy.symmetricWeight_functionalInvariant n (hw n) (hp n))

def sectorWeightGraph : ∀ n, Analysis.WeightedGraph (Fock.Sector n) (Fock.Sector n)
  | 0 => scalarWeightGraph (w 0 0) (hw1 0 0)
  | n+1 => Analysis.restrictedWeightedGraph (weightInvariant w hw hw1 hp (n+1))

def weightedGraph : Analysis.WeightedGraph Fock.Space Fock.Space :=
  sumWeightedGraph (sectorWeightGraph w hw hw1 hp)

def coordinates :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) ≃ₗᵢ[ℂ] Fock.Space :=
  Analysis.weightedDomainIsometry (weightedGraph w hw hw1 hp)

example : CompleteSpace (Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) := inferInstance

theorem sectorWeightProduct_ae (n : ℕ) (u : (sectorWeightGraph w hw hw1 hp n).domain) :
    (fun k => (w n k : ℂ) • Energy.physicalSector n (u : Fock.Sector n) k) =ᵐ[Fock.sectorMeasure n]
      Energy.physicalSector n ((sectorWeightGraph w hw hw1 hp n).product u) := by
  cases n with
  | zero =>
    change (⊤ : Submodule ℂ ℂ) at u
    filter_upwards [Fock.vacuumEmbedding_ae (u : ℂ),
      Fock.vacuumEmbedding_ae ((sectorWeightGraph w hw hw1 hp 0).product u)] with k hu hv
    change (w 0 k : ℂ) * Fock.vacuumEmbedding (u : ℂ) k =
      Fock.vacuumEmbedding ((sectorWeightGraph w hw hw1 hp 0).product u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact MathPhys.L2.realMultiplier_ae (w (n+1))
      (Analysis.restrictedWeightInput (Fock.symmetricSector (n+1)) (w (n+1)) u)

theorem sectorWeightProduct_norm_sq (n : ℕ) (u : (sectorWeightGraph w hw hw1 hp n).domain) :
    ‖(sectorWeightGraph w hw hw1 hp n).product u‖ ^ 2 =
      ∫ k, (w n k)^2 * ‖Energy.physicalSector n (u : Fock.Sector n) k‖^2 ∂Fock.sectorMeasure n := by
  rw [← (Energy.physicalSector n).norm_map ((sectorWeightGraph w hw hw1 hp n).product u),
    MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [sectorWeightProduct_ae w hw hw1 hp n u] with k hk
  rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sectorWeightProduct_graph_iff (n : ℕ) (u v : Fock.Sector n) :
    (u,v) ∈ (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp) n).graph ↔
      (fun k => (w n k : ℂ) • Energy.physicalSector n u k) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n v := by
  constructor
  · intro h
    obtain ⟨a, ha, hv⟩ := (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp) n).mem_graph_iff.mp h
    change (sectorWeightGraph w hw hw1 hp n).product a = v at hv
    simpa only [ha, hv] using sectorWeightProduct_ae w hw hw1 hp n a
  · intro h
    have hu : u ∈ (sectorWeightGraph w hw hw1 hp n).domain := by
      cases n with
      | zero =>
        change (show ℂ from u) ∈ (⊤ : Submodule ℂ ℂ)
        exact Submodule.mem_top
      | succ n => exact ⟨Energy.physicalSector (n+1) v, h⟩
    have hv : (sectorWeightGraph w hw hw1 hp n).product ⟨u,hu⟩ = v := by
      apply (Energy.physicalSector n).injective
      apply Lp.ext
      exact (sectorWeightProduct_ae w hw hw1 hp n ⟨u,hu⟩).symm.trans h
    exact (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp) n).mem_graph_iff.mpr
      ⟨⟨u,hu⟩,rfl,hv⟩

/-- Exact physical domain: the weighted products must be the coordinates of
one square-summable Fock vector. -/
theorem weightedDomain_iff (u : Fock.Space) :
    u ∈ (weightedGraph w hw hw1 hp).domain ↔
      ∃ v : Fock.Space, ∀ n,
        (fun k => (w n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
          Energy.physicalSector n (v n) := by
  rw [show (weightedGraph w hw hw1 hp).domain =
    (lp.directSum (E := Fock.Sector) (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp))).domain from rfl,
    lp.directSum_domain_iff]
  exact exists_congr (fun v => forall_congr' (fun n => sectorWeightProduct_graph_iff w hw hw1 hp n _ _))

theorem sectorWeightProduct_inner (n : ℕ)
    (u v : (sectorWeightGraph w hw hw1 hp n).domain) :
    ⟪(sectorWeightGraph w hw hw1 hp n).product u,
      (sectorWeightGraph w hw hw1 hp n).product v⟫_ℂ =
      ∫ k, ((w n k * w n k : ℝ) : ℂ) *
        ⟪Energy.physicalSector n (u : Fock.Sector n) k,Energy.physicalSector n (v : Fock.Sector n) k⟫_ℂ
          ∂Fock.sectorMeasure n := by
  rw [← (Energy.physicalSector n).inner_map_map
    ((sectorWeightGraph w hw hw1 hp n).product u)
    ((sectorWeightGraph w hw hw1 hp n).product v), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectorWeightProduct_ae w hw hw1 hp n u,
    sectorWeightProduct_ae w hw hw1 hp n v] with k hu hv
  rw [← hu, ← hv, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [Complex.ofReal_mul]
  ring

def physicalValue (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) : Fock.Space :=
  ((show (weightedGraph w hw hw1 hp).domain from u) : Fock.Space)

theorem weighted_sector_norm_sq
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) (n : ℕ) :
    ‖lp.directSum (E := Fock.Sector)
      (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp))
        (show (weightedGraph w hw hw1 hp).domain from u) n‖ ^ 2 =
      ∫ k, (w n k)^2 * ‖Energy.physicalSector n (physicalValue w hw hw1 hp u n) k‖^2
        ∂Fock.sectorMeasure n := by
  let a : (weightedGraph w hw hw1 hp).domain := u
  let s := lp.directSumInput (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n
  have he := (lp.directSum_apply (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n).symm
  change (sectorWeightGraph w hw hw1 hp n).product s =
    lp.directSum (E := Fock.Sector)
      (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n at he
  change ‖lp.directSum (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n‖^2 = _
  rw [← he]
  exact sectorWeightProduct_norm_sq w hw hw1 hp n s

theorem weighted_norm_sq
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    ‖u‖^2 = ∑' n, ∫ k, (w n k)^2 * ‖Energy.physicalSector n (physicalValue w hw hw1 hp u n) k‖^2
      ∂Fock.sectorMeasure n := by
  have h := weightedSum_norm_sq (sectorWeightGraph w hw hw1 hp) u
  exact h.trans (tsum_congr (weighted_sector_norm_sq w hw hw1 hp u))

theorem weighted_integrals_summable
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    Summable (fun n => ∫ k, (w n k)^2 * ‖Energy.physicalSector n (physicalValue w hw hw1 hp u n) k‖^2
      ∂Fock.sectorMeasure n) := by
  have h := (Analysis.memℓp_two_iff_sq _).mp
    (lp.directSum (E := Fock.Sector)
      (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp))
        (show (weightedGraph w hw hw1 hp).domain from u)).property
  exact h.congr (weighted_sector_norm_sq w hw hw1 hp u)

theorem weighted_inner
    (u v : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    ⟪u,v⟫_ℂ = ∑' n, ∫ k, ((w n k * w n k : ℝ) : ℂ) *
      ⟪Energy.physicalSector n (physicalValue w hw hw1 hp u n) k,
        Energy.physicalSector n (physicalValue w hw hw1 hp v n) k⟫_ℂ ∂Fock.sectorMeasure n := by
  let a : (weightedGraph w hw hw1 hp).domain := u
  let b : (weightedGraph w hw hw1 hp).domain := v
  let A := lp.directSum (E := Fock.Sector) (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp))
  change ⟪A a,A b⟫_ℂ = _
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  let s := lp.directSumInput (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n
  let t := lp.directSumInput (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) b n
  have hu := (lp.directSum_apply (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n).symm
  have hv := (lp.directSum_apply (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) b n).symm
  change (sectorWeightGraph w hw hw1 hp n).product s = A a n at hu
  change (sectorWeightGraph w hw hw1 hp n).product t = A b n at hv
  rw [← hu, ← hv]
  exact sectorWeightProduct_inner w hw hw1 hp n s t

def inclusion :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) →L[ℂ] Fock.Space :=
  (weightedGraph w hw hw1 hp).embedding.comp
    (coordinates w hw hw1 hp).toLinearIsometry.toContinuousLinearMap

theorem inclusion_apply
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    inclusion w hw hw1 hp u = physicalValue w hw hw1 hp u :=
  Analysis.weightedDomain_embedding (weightedGraph w hw hw1 hp) u

theorem inclusion_norm_le
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    ‖inclusion w hw hw1 hp u‖ ≤ ‖u‖ := by
  let G := weightedGraph w hw hw1 hp
  have h := (G.embedding.le_opNorm ((coordinates w hw hw1 hp) u)).trans
    (mul_le_mul_of_nonneg_right G.embedding_norm_le (norm_nonneg _))
  rw [one_mul, LinearIsometryEquiv.norm_map] at h
  exact h

theorem inclusion_injective : Function.Injective (inclusion w hw hw1 hp) := by
  intro u v h
  apply (coordinates w hw hw1 hp).injective
  apply (weightedGraph w hw hw1 hp).embedding_injective
  exact h

theorem inclusion_dense : DenseRange (inclusion w hw hw1 hp) := by
  let G := weightedGraph w hw hw1 hp
  have hr : Set.range (inclusion w hw hw1 hp) = Set.range G.embedding := by
    ext u
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨coordinates w hw hw1 hp x,rfl⟩
    · rintro ⟨x,rfl⟩
      refine ⟨(coordinates w hw hw1 hp).symm x,?_⟩
      change G.embedding ((coordinates w hw hw1 hp)
        ((coordinates w hw hw1 hp).symm x)) = G.embedding x
      rw [LinearIsometryEquiv.apply_symm_apply]
  change Dense (Set.range (inclusion w hw hw1 hp))
  rw [hr]
  exact G.embedding_dense

end ArbitraryWeights
end WeakCoupling.Energy.Domains
