module

public import MathPhys
public import WeakCoupling.Analysis.L2.Weighted
public import WeakCoupling.Analysis.L2.RealMultiplier
public import WeakCoupling.Analysis.HilbertSum.Limits
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Weighted domains and inverse-weight embeddings

Positive multiplication weights define complete graph domains through their bounded
reciprocals. The construction extends to invariant closed subspaces and Hilbert sums,
with cutoff approximation and exact graph-norm identities.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Analysis

section GraphInterfaces
variable {A B W V : Type*}
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V] [NormedSpace ℂ V]

structure WeightedGraph (A W : Type*) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup W] [NormedSpace ℂ W] where
  domain : Submodule ℂ A
  embedding : W →L[ℂ] A
  embedding_injective : Function.Injective embedding
  embedding_norm_le : ‖embedding‖ ≤ 1
  embedding_dense : DenseRange embedding
  product : domain →ₗ[ℂ] W
  embedding_mem : ∀ w, embedding w ∈ domain
  product_embedding : ∀ w, product ⟨embedding w,embedding_mem w⟩ = w
  embedding_product : ∀ u : domain, embedding (product u) = (u : A)

variable (G : WeightedGraph A W) (K : WeightedGraph B V)

end GraphInterfaces

section WeightedDomainNorm
variable {A W : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def WeightedDomain (G : WeightedGraph A W) : Type _ := G.domain

instance weightedDomainAddCommGroup (G : WeightedGraph A W) : AddCommGroup (WeightedDomain G) :=
  inferInstanceAs (AddCommGroup G.domain)
instance weightedDomainModule (G : WeightedGraph A W) : Module ℂ (WeightedDomain G) :=
  inferInstanceAs (Module ℂ G.domain)

lemma weightedGraph_product_injective (G : WeightedGraph A W) : Function.Injective G.product := by
  intro u v he
  apply Subtype.ext
  simpa only [G.embedding_product] using congrArg G.embedding he

lemma weightedGraph_product_surjective (G : WeightedGraph A W) : Function.Surjective G.product :=
  fun w => ⟨⟨G.embedding w,G.embedding_mem w⟩,G.product_embedding w⟩

def weightedDomainCoordinates (G : WeightedGraph A W) : WeightedDomain G ≃ₗ[ℂ] W :=
  LinearEquiv.ofBijective G.product ⟨weightedGraph_product_injective G,weightedGraph_product_surjective G⟩

instance weightedDomainNormedAddCommGroup (G : WeightedGraph A W) : NormedAddCommGroup (WeightedDomain G) :=
  NormedAddCommGroup.induced _ _ (weightedDomainCoordinates G) (weightedDomainCoordinates G).injective

instance weightedDomainInnerProductSpace (G : WeightedGraph A W) : InnerProductSpace ℂ (WeightedDomain G) :=
  InnerProductSpace.induced (weightedDomainCoordinates G).toLinearMap

def weightedDomainIsometry (G : WeightedGraph A W) : WeightedDomain G ≃ₗᵢ[ℂ] W where
  toLinearEquiv := weightedDomainCoordinates G
  norm_map' _ := rfl

instance weightedDomainCompleteSpace (G : WeightedGraph A W) [CompleteSpace W] : CompleteSpace (WeightedDomain G) := by
  let i := weightedDomainIsometry G
  let e : WeightedDomain G ≃ᵤ W :=
    { toEquiv := i.toLinearEquiv.toEquiv
      uniformContinuous_toFun := i.isometry.uniformContinuous
      uniformContinuous_invFun := i.symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

lemma weightedDomain_norm (G : WeightedGraph A W) (u : WeightedDomain G) :
    ‖u‖ = ‖G.product (u : G.domain)‖ := rfl

lemma weightedDomain_embedding (G : WeightedGraph A W) (u : WeightedDomain G) :
    G.embedding (weightedDomainIsometry G u) = G.domain.subtype (show G.domain from u) :=
  G.embedding_product (show G.domain from u)
end WeightedDomainNorm

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} {w : X → ℝ}

def reciprocalMap (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  MathPhys.L2.boundedMultiplier (fun x => (((w x)⁻¹ : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp hw.inv) (MathPhys.WeightedL2.reciprocal_bound hw1)

lemma reciprocalMap_apply (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : Lp H 2 μ) :
    reciprocalMap hw hw1 f = MathPhys.WeightedL2.embedding hw hw1
      ((MathPhys.WeightedL2.coordinates (H := H) (w := w) (μ := μ)).symm f) := by
  change reciprocalMap hw hw1 f = reciprocalMap hw hw1
    (MathPhys.WeightedL2.coordinates ((MathPhys.WeightedL2.coordinates (H := H) (w := w) (μ := μ)).symm f))
  rw [LinearIsometryEquiv.apply_symm_apply]

lemma reciprocalMap_norm_le (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : Lp H 2 μ) :
    ‖reciprocalMap hw hw1 f‖ ≤ ‖f‖ := by
  rw [reciprocalMap_apply]
  exact (MathPhys.WeightedL2.embedding_norm_le hw hw1 _).trans_eq (LinearIsometryEquiv.norm_map _ _)

lemma reciprocalMap_injective (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    Function.Injective (reciprocalMap (H := H) (μ := μ) hw hw1) := by
  intro f g h
  rw [reciprocalMap_apply,reciprocalMap_apply] at h
  exact (MathPhys.WeightedL2.coordinates (H := H) (w := w) (μ := μ)).symm.injective
    (MathPhys.WeightedL2.embedding_injective hw hw1 h)

lemma reciprocalMap_mem_domain (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : Lp H 2 μ) :
    reciprocalMap hw hw1 f ∈ (MathPhys.L2.realMultiplier (H := H) w μ).domain := by
  rw [reciprocalMap_apply]
  exact MathPhys.WeightedL2.embedding_mem_domain hw hw1 _

lemma reciprocalMap_product (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : Lp H 2 μ) :
    MathPhys.L2.realMultiplier w μ ⟨reciprocalMap hw hw1 f,reciprocalMap_mem_domain hw hw1 f⟩ = f := by
  have h := MathPhys.WeightedL2.product_embedding_ae hw hw1
    ((MathPhys.WeightedL2.coordinates (H := H) (w := w) (μ := μ)).symm f)
  rw [← reciprocalMap_apply hw hw1 f,LinearIsometryEquiv.apply_symm_apply] at h
  apply Lp.ext
  exact (MathPhys.L2.realMultiplier_ae w _).symm.trans h

lemma reciprocalMap_inverse (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x)
    (u : (MathPhys.L2.realMultiplier (H := H) w μ).domain) :
    reciprocalMap hw hw1 (MathPhys.L2.realMultiplier w μ u) = (u : Lp H 2 μ) := by
  have hu : (u : Lp H 2 μ) ∈ Set.range (MathPhys.WeightedL2.embedding (H := H) hw hw1) := by
    rw [MathPhys.WeightedL2.embedding_range]
    exact u.property
  obtain ⟨f,hf⟩ := hu
  have ha := MathPhys.WeightedL2.product_embedding_ae hw hw1 f
  rw [hf] at ha
  have he : MathPhys.L2.realMultiplier w μ u = MathPhys.WeightedL2.coordinates f := by
    apply Lp.ext
    exact (MathPhys.L2.realMultiplier_ae w u).symm.trans ha
  rw [he,reciprocalMap_apply,LinearIsometryEquiv.symm_apply_apply]
  exact hf

omit [MeasurableSpace X] in

structure WeightInvariant (S : ClosedSubmodule ℂ (Lp H 2 μ)) (hw : Measurable w)
    (hw1 : ∀ x, 1 ≤ w x) : Prop where
  reciprocal : ∀ u : S, reciprocalMap hw hw1 (u : Lp H 2 μ) ∈ S
  cutoff : ∀ n : ℕ, 1 ≤ n → ∀ u : S, MathPhys.L2.realCutoff hw n (u : Lp H 2 μ) ∈ S
  truncated : ∀ n : ℕ, 1 ≤ n → ∀ u : S, MathPhys.L2.truncatedReal hw n (u : Lp H 2 μ) ∈ S

lemma invariant_product_mem {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1)
    (u : (MathPhys.L2.realMultiplier (H := H) w μ).domain) (hu : (u : Lp H 2 μ) ∈ S) :
    MathPhys.L2.realMultiplier w μ u ∈ S := by
  have hs (n : ℕ) : MathPhys.L2.realCutoff hw (n+1) (MathPhys.L2.realMultiplier w μ u) ∈ S := by
    rw [MathPhys.L2.realCutoff_action]
    exact h.truncated (n+1) (Nat.succ_le_succ (Nat.zero_le n)) ⟨u,hu⟩
  have ht := (MathPhys.L2.realCutoff_tendsto hw (MathPhys.L2.realMultiplier w μ u)).comp
    (Filter.tendsto_add_atTop_nat 1)
  exact S.isClosed.mem_of_tendsto ht (Filter.Eventually.of_forall hs)

def restrictedWeightDomain (S : ClosedSubmodule ℂ (Lp H 2 μ)) (w : X → ℝ) : Submodule ℂ S :=
  (MathPhys.L2.realMultiplier (H := H) w μ).domain.comap S.toSubmodule.subtype

def restrictedWeightInput (S : ClosedSubmodule ℂ (Lp H 2 μ)) (w : X → ℝ) :
    restrictedWeightDomain S w →ₗ[ℂ] (MathPhys.L2.realMultiplier (H := H) w μ).domain where
  toFun u := ⟨(u : S),u.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def restrictedWeightProduct {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : restrictedWeightDomain S w →ₗ[ℂ] S :=
  ((MathPhys.L2.realMultiplier (H := H) w μ).toFun.comp (restrictedWeightInput S w)).codRestrict
    S.toSubmodule (fun u => invariant_product_mem h (restrictedWeightInput S w u) (u : S).property)

def RestrictedWeightedCarrier (S : ClosedSubmodule ℂ (Lp H 2 μ)) (_w : X → ℝ) : Type _ := S

instance restrictedCarrierNormedAddCommGroup (S : ClosedSubmodule ℂ (Lp H 2 μ)) :
    NormedAddCommGroup (RestrictedWeightedCarrier S w) := inferInstanceAs (NormedAddCommGroup S)
instance restrictedCarrierNormedSpace (S : ClosedSubmodule ℂ (Lp H 2 μ)) :
    NormedSpace ℂ (RestrictedWeightedCarrier S w) := inferInstanceAs (NormedSpace ℂ S)

def restrictedCoordinates (S : ClosedSubmodule ℂ (Lp H 2 μ)) (w : X → ℝ) :
    RestrictedWeightedCarrier S w ≃ₗᵢ[ℂ] S := LinearIsometryEquiv.refl ℂ S

def restrictedReciprocal {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : S →L[ℂ] S :=
  ((reciprocalMap hw hw1).comp S.toSubmodule.subtypeL).codRestrict S.toSubmodule h.reciprocal

def restrictedWeightEmbedding {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : RestrictedWeightedCarrier S w →L[ℂ] S :=
  (restrictedReciprocal h).comp (restrictedCoordinates S w).toLinearIsometry.toContinuousLinearMap

lemma restrictedWeightEmbedding_norm {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : ‖restrictedWeightEmbedding h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖reciprocalMap hw hw1 ((restrictedCoordinates S w f : S) : Lp H 2 μ)‖ ≤ 1*‖f‖
  rw [one_mul]
  exact (reciprocalMap_norm_le hw hw1 _).trans_eq ((restrictedCoordinates S w).norm_map f)

lemma restrictedWeightEmbedding_injective {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : Function.Injective (restrictedWeightEmbedding h) := by
  intro f g he
  apply (restrictedCoordinates S w).injective
  apply Subtype.ext
  apply reciprocalMap_injective hw hw1
  exact congrArg (fun u : S => (u : Lp H 2 μ)) he

lemma restrictedWeightEmbedding_mem {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) (f : RestrictedWeightedCarrier S w) :
    restrictedWeightEmbedding h f ∈ restrictedWeightDomain S w :=
  reciprocalMap_mem_domain hw hw1 _

def restrictedCarrierProduct {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) :
    restrictedWeightDomain S w →ₗ[ℂ] RestrictedWeightedCarrier S w :=
  (restrictedCoordinates S w).symm.toLinearMap.comp (restrictedWeightProduct h)

lemma restricted_product_embedding {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) (f : RestrictedWeightedCarrier S w) :
    restrictedCarrierProduct h ⟨restrictedWeightEmbedding h f,restrictedWeightEmbedding_mem h f⟩ = f := by
  apply (restrictedCoordinates S w).injective
  apply Subtype.ext
  change MathPhys.L2.realMultiplier (H := H) w μ
    ⟨reciprocalMap hw hw1 ((restrictedCoordinates S w f : S) : Lp H 2 μ),_⟩ =
      ((restrictedCoordinates S w f : S) : Lp H 2 μ)
  exact reciprocalMap_product hw hw1 _

lemma restricted_embedding_product {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) (u : restrictedWeightDomain S w) :
    restrictedWeightEmbedding h (restrictedCarrierProduct h u) = (u : S) := by
  apply Subtype.ext
  change reciprocalMap hw hw1 (MathPhys.L2.realMultiplier (H := H) w μ (restrictedWeightInput S w u)) =
    ((u : S) : Lp H 2 μ)
  exact reciprocalMap_inverse hw hw1 _

lemma restrictedWeightEmbedding_range {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) :
    Set.range (restrictedWeightEmbedding h) = (restrictedWeightDomain S w : Set S) := by
  ext u
  constructor
  · rintro ⟨f,rfl⟩
    exact restrictedWeightEmbedding_mem h f
  · intro hu
    exact ⟨restrictedCarrierProduct h ⟨u,hu⟩,restricted_embedding_product h ⟨u,hu⟩⟩

lemma restrictedWeightEmbedding_dense {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) : DenseRange (restrictedWeightEmbedding h) := by
  intro u
  let v : ℕ → S := fun n => ⟨MathPhys.L2.realCutoff hw (n+1) (u : Lp H 2 μ),
    h.cutoff (n+1) (Nat.succ_le_succ (Nat.zero_le n)) u⟩
  have ht : Tendsto v atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    exact (MathPhys.L2.realCutoff_tendsto hw (u : Lp H 2 μ)).comp (tendsto_add_atTop_nat 1)
  apply mem_closure_of_tendsto ht
  apply Eventually.of_forall
  intro n
  rw [restrictedWeightEmbedding_range]
  exact MathPhys.L2.realCutoff_mem_domain hw (n+1) (u : Lp H 2 μ)

def restrictedWeightedGraph {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    {hw1 : ∀ x, 1 ≤ w x} (h : WeightInvariant S hw hw1) :
    WeightedGraph S (RestrictedWeightedCarrier S w) where
  domain := restrictedWeightDomain S w
  embedding := restrictedWeightEmbedding h
  embedding_injective := restrictedWeightEmbedding_injective h
  embedding_norm_le := restrictedWeightEmbedding_norm h
  embedding_dense := restrictedWeightEmbedding_dense h
  product := restrictedCarrierProduct h
  embedding_mem := restrictedWeightEmbedding_mem h
  product_embedding := restricted_product_embedding h
  embedding_product := restricted_embedding_product h

lemma reciprocalMap_weighted_ae (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (u : Lp H 2 μ) :
    (fun x => (w x : ℂ) • reciprocalMap hw hw1 u x) =ᵐ[μ] u := by
  have h := MathPhys.WeightedL2.product_embedding_ae hw hw1
    ((MathPhys.WeightedL2.coordinates (H := H) (w := w) (μ := μ)).symm u)
  rw [← reciprocalMap_apply hw hw1 u,LinearIsometryEquiv.apply_symm_apply] at h
  exact h

section Diagonal
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, NormedSpace ℂ (E n)]

lemma diagonal_mem (T : ∀ n, E n →L[ℂ] E n) {c : ℝ} (hT : ∀ n, ‖T n‖ ≤ c) (u : lp E 2) :
    Memℓp (fun n => T n (u n)) 2 := by
  have hu := (WeakCoupling.Analysis.memℓp_two_iff_sq _).mp u.property
  have hb : Summable (fun n => (c*‖u n‖) ^ 2) := by
    simpa only [mul_pow] using hu.mul_left (c ^ 2)
  apply WeakCoupling.Analysis.dominated_memℓp hb
  intro n
  exact ((T n).le_opNorm (u n)).trans (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))

def diagonalLinear (T : ∀ n, E n →L[ℂ] E n) {c : ℝ} (hT : ∀ n, ‖T n‖ ≤ c) :
    lp E 2 →ₗ[ℂ] lp E 2 where
  toFun u := ⟨(fun n => T n (u n)),diagonal_mem T hT u⟩
  map_add' u v := by apply lp.ext; funext n; exact (T n).map_add (u n) (v n)
  map_smul' r u := by apply lp.ext; funext n; exact (T n).map_smul r (u n)

lemma diagonalMap_apply (T : ∀ n, E n →L[ℂ] E n) {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ n, ‖T n‖ ≤ c) (u : lp E 2) (n : ℕ) : lp.diagonalMap T hc hT u n = T n (u n) := rfl

lemma diagonalMap_opNorm (T : ∀ n, E n →L[ℂ] E n) {c : ℝ} (hc : 0 ≤ c)
    (hT : ∀ n, ‖T n‖ ≤ c) : ‖lp.diagonalMap T hc hT‖ ≤ c :=
  ContinuousLinearMap.opNorm_le_bound _ hc (lp.diagonalMap_norm_le T hc hT)

lemma diagonalMap_tendsto (T : ℕ → ∀ n, E n →L[ℂ] E n) (hT : ∀ R n, ‖T R n‖ ≤ 1)
    (ht : ∀ n (u : E n), Tendsto (fun R => T R n u) atTop (𝓝 u)) (u : lp E 2) :
    Tendsto (fun R => lp.diagonalMap (T R) zero_le_one (hT R) u) atTop (𝓝 u) := by
  apply WeakCoupling.Analysis.dominated_lp_tendsto ((WeakCoupling.Analysis.memℓp_two_iff_sq _).mp u.property)
  · intro R n
    change ‖T R n (u n)‖ ≤ ‖u n‖
    have hn := mul_le_mul_of_nonneg_right (hT R n) (norm_nonneg (u n))
    exact ((T R n).le_opNorm (u n)).trans (by simpa only [one_mul] using hn)
  · intro n
    exact ht n (u n)
end Diagonal

def reciprocalWeightFunction (t : ℝ) : ℂ := (((max 1 t)⁻¹ : ℝ) : ℂ)
def cutoffWeightFunction (n : ℕ) : ℝ → ℂ := {t | t ≤ (n : ℝ)}.indicator (fun _ => 1)
def truncatedWeightFunction (n : ℕ) : ℝ → ℂ :=
  {t | 1 ≤ t ∧ t ≤ (n : ℝ)}.indicator (fun t => (t : ℂ))

lemma reciprocalWeightFunction_measurable : Measurable reciprocalWeightFunction :=
  Complex.continuous_ofReal.measurable.comp ((measurable_const.max measurable_id).inv)

lemma cutoffWeightFunction_measurable (n : ℕ) : Measurable (cutoffWeightFunction n) :=
  measurable_const.indicator (measurableSet_le measurable_id measurable_const)

lemma truncatedWeightFunction_measurable (n : ℕ) : Measurable (truncatedWeightFunction n) :=
  Complex.continuous_ofReal.measurable.indicator
    ((measurableSet_le measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const))

lemma reciprocalWeightFunction_bound (t : ℝ) : ‖reciprocalWeightFunction t‖ ≤ 1 := by
  have ht : 1 ≤ max 1 t := le_max_left _ _
  rw [reciprocalWeightFunction,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht))]
  exact inv_le_one_of_one_le₀ ht

lemma cutoffWeightFunction_bound (n : ℕ) (t : ℝ) : ‖cutoffWeightFunction n t‖ ≤ 1 := by
  by_cases ht : t ≤ (n : ℝ) <;> simp [cutoffWeightFunction,ht]

lemma truncatedWeightFunction_bound (n : ℕ) (t : ℝ) : ‖truncatedWeightFunction n t‖ ≤ (n : ℝ) := by
  by_cases ht : 1 ≤ t ∧ t ≤ (n : ℝ)
  · have hm : t ∈ {t : ℝ | 1 ≤ t ∧ t ≤ (n : ℝ)} := ht
    simpa only [truncatedWeightFunction,Set.indicator_of_mem hm,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht.1)] using ht.2
  · have hm : t ∉ {t : ℝ | 1 ≤ t ∧ t ≤ (n : ℝ)} := ht
    simp only [truncatedWeightFunction,Set.indicator_of_notMem hm,norm_zero]
    exact Nat.cast_nonneg n

section FunctionalInvariance
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X} {w : X → ℝ}

lemma boundedMultiplier_coeff_congr {a b : X → ℂ} {ha : Measurable a} {hb : Measurable b}
    {c d : ℝ} {hca : ∀ᵐ x ∂μ, ‖a x‖ ≤ c} {hcb : ∀ᵐ x ∂μ, ‖b x‖ ≤ d}
    (he : a =ᵐ[μ] b) (u : Lp H 2 μ) :
    MathPhys.L2.boundedMultiplier a ha hca u = MathPhys.L2.boundedMultiplier b hb hcb u := by
  apply Lp.ext
  filter_upwards [MathPhys.L2.boundedMultiplier_ae a ha hca u,
    MathPhys.L2.boundedMultiplier_ae b hb hcb u,he] with x ha hb he
  rw [← ha,← hb,he]

def FunctionalWeightInvariant (S : ClosedSubmodule ℂ (Lp H 2 μ)) (hw : Measurable w) : Prop :=
  ∀ (a : ℝ → ℂ) (ha : Measurable a) {c : ℝ} (hc : ∀ t, ‖a t‖ ≤ c) (u : S),
    MathPhys.L2.boundedMultiplier (a ∘ w) (ha.comp hw)
      (Eventually.of_forall (fun x => hc (w x))) (u : Lp H 2 μ) ∈ S

lemma weightInvariant_of_functional {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
    (hw1 : ∀ x, 1 ≤ w x) (h : FunctionalWeightInvariant S hw) : WeightInvariant S hw hw1 := by
  constructor
  · intro u
    have hs := h reciprocalWeightFunction reciprocalWeightFunction_measurable reciprocalWeightFunction_bound u
    have he : reciprocalMap hw hw1 (u : Lp H 2 μ) =
        MathPhys.L2.boundedMultiplier (reciprocalWeightFunction ∘ w)
          (WeakCoupling.Analysis.reciprocalWeightFunction_measurable.comp hw)
          (Eventually.of_forall (fun x => reciprocalWeightFunction_bound (w x))) (u : Lp H 2 μ) := by
      apply boundedMultiplier_coeff_congr
      exact Eventually.of_forall (fun x => by simp [reciprocalWeightFunction,max_eq_right (hw1 x)])
    rw [he]
    exact hs
  · intro n _hn u
    have hs := h (cutoffWeightFunction n) (cutoffWeightFunction_measurable n) (cutoffWeightFunction_bound n) u
    have he : MathPhys.L2.realCutoff hw n (u : Lp H 2 μ) =
        MathPhys.L2.boundedMultiplier (cutoffWeightFunction n ∘ w)
          ((cutoffWeightFunction_measurable n).comp hw)
          (Eventually.of_forall (fun x => cutoffWeightFunction_bound n (w x))) (u : Lp H 2 μ) := by
      refine boundedMultiplier_coeff_congr
        (ha := measurable_const.indicator (MathPhys.L2.realCutoffSet_measurable hw n))
        (c := 1) (hca := Eventually.of_forall (fun x => by
          by_cases hx : x ∈ MathPhys.L2.realCutoffSet w n <;> simp [hx])) ?_ _
      exact Eventually.of_forall (fun x => by
        simp [MathPhys.L2.realCutoffSet,cutoffWeightFunction,Set.indicator,
          abs_of_nonneg (zero_le_one.trans (hw1 x))])
    rw [he]
    exact hs
  · intro n _hn u
    have hs := h (truncatedWeightFunction n) (truncatedWeightFunction_measurable n) (truncatedWeightFunction_bound n) u
    have he : MathPhys.L2.truncatedReal hw n (u : Lp H 2 μ) =
        MathPhys.L2.boundedMultiplier (truncatedWeightFunction n ∘ w)
          ((truncatedWeightFunction_measurable n).comp hw)
          (Eventually.of_forall (fun x => truncatedWeightFunction_bound n (w x))) (u : Lp H 2 μ) := by
      apply boundedMultiplier_coeff_congr
      exact Eventually.of_forall (fun x => by
        simp [MathPhys.L2.realCutoffSet,truncatedWeightFunction,Set.indicator,hw1 x,
          abs_of_nonneg (zero_le_one.trans (hw1 x))])
    rw [he]
    exact hs
end FunctionalInvariance

section GraphNorms
variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure X}

def multiplierGraphWeight (m : X → ℝ) (x : X) : ℝ := Real.sqrt (1+m x ^ 2)

lemma multiplierGraphWeight_measurable {m : X → ℝ} (hm : Measurable m) : Measurable (multiplierGraphWeight m) :=
  (measurable_const.add (hm.pow_const 2)).sqrt

omit [MeasurableSpace X] in
lemma multiplierGraphWeight_lower (m : X → ℝ) (x : X) : 1 ≤ multiplierGraphWeight m x := by
  have hs := Real.sq_sqrt (show 0 ≤ 1+m x ^ 2 by nlinarith [sq_nonneg (m x)])
  have hp := Real.sqrt_nonneg (1+m x ^ 2)
  change 1 ≤ Real.sqrt (1+m x ^ 2)
  nlinarith [sq_nonneg (m x)]

omit [MeasurableSpace X] in

lemma graphWeight_pointwise (m : ℝ) (u : H) :
    ‖(Real.sqrt (1+m ^ 2) : ℂ) • u‖ ^ 2 = ‖u‖ ^ 2+‖(m : ℂ) • u‖ ^ 2 := by
  simp only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (show 0 ≤ 1+m ^ 2 by nlinarith [sq_nonneg m])]
  ring

lemma multiplierGraphWeight_mem {m : X → ℝ} (hm : Measurable m)
    (u : (MathPhys.L2.realMultiplier (H := H) m μ).domain) :
    (u : Lp H 2 μ) ∈ (MathPhys.L2.realMultiplier (H := H) (multiplierGraphWeight m) μ).domain := by
  apply (MathPhys.L2.realMultiplier_domain _ _).mpr
  have hmu := (MathPhys.L2.realMultiplier_domain m (u : Lp H 2 μ)).mp u.property
  have hiu := (Lp.memLp (u : Lp H 2 μ)).integrable_norm_pow (p := 2) (by norm_num)
  have him := hmu.integrable_norm_pow (p := 2) (by norm_num)
  have he : (fun x => ‖(multiplierGraphWeight m x : ℂ) • (u : Lp H 2 μ) x‖ ^ 2) =ᵐ[μ]
      (fun x => ‖(u : Lp H 2 μ) x‖ ^ 2+‖(m x : ℂ) • (u : Lp H 2 μ) x‖ ^ 2) :=
    Eventually.of_forall (fun x => graphWeight_pointwise (m x) ((u : Lp H 2 μ) x))
  apply (memLp_two_iff_integrable_sq_norm
    ((Complex.continuous_ofReal.measurable.comp (multiplierGraphWeight_measurable hm)).aestronglyMeasurable.smul
      (Lp.memLp (u : Lp H 2 μ)).aestronglyMeasurable)).mpr
  exact (hiu.add him).congr he.symm

lemma multiplierGraphWeight_domain {m : X → ℝ} (hm : Measurable m) :
    (MathPhys.L2.realMultiplier (H := H) (multiplierGraphWeight m) μ).domain =
      (MathPhys.L2.realMultiplier (H := H) m μ).domain := by
  ext u
  constructor
  · intro hu
    apply (MathPhys.L2.realMultiplier_domain _ _).mpr
    have hf := (MathPhys.L2.realMultiplier_domain (multiplierGraphWeight m) u).mp hu
    apply hf.of_le_mul (c := 1)
      ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.smul (Lp.memLp u).aestronglyMeasurable)
    apply Eventually.of_forall
    intro x
    rw [one_mul]
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
    have he : ‖(multiplierGraphWeight m x : ℂ) • u x‖ ^ 2 =
        ‖u x‖ ^ 2+‖(m x : ℂ) • u x‖ ^ 2 := graphWeight_pointwise (m x) (u x)
    change ‖(m x : ℂ) • u x‖*‖(m x : ℂ) • u x‖ ≤
      ‖(multiplierGraphWeight m x : ℂ) • u x‖*‖(multiplierGraphWeight m x : ℂ) • u x‖
    nlinarith [sq_nonneg ‖u x‖]
  · intro hu
    exact multiplierGraphWeight_mem hm ⟨u,hu⟩

def multiplierGraphInput {m : X → ℝ} (hm : Measurable m)
    (u : (MathPhys.L2.realMultiplier (H := H) m μ).domain) :
    (MathPhys.L2.realMultiplier (H := H) (multiplierGraphWeight m) μ).domain :=
  ⟨u,multiplierGraphWeight_mem hm u⟩

lemma multiplierGraphWeight_norm_sq {m : X → ℝ} (hm : Measurable m)
    (u : (MathPhys.L2.realMultiplier (H := H) m μ).domain) :
    ‖MathPhys.L2.realMultiplier (multiplierGraphWeight m) μ (multiplierGraphInput hm u)‖ ^ 2 =
      ‖(u : Lp H 2 μ)‖ ^ 2+‖MathPhys.L2.realMultiplier m μ u‖ ^ 2 := by
  have hiu := (Lp.memLp (u : Lp H 2 μ)).integrable_norm_pow (p := 2) (by norm_num)
  have him := (Lp.memLp (MathPhys.L2.realMultiplier m μ u)).integrable_norm_pow (p := 2) (by norm_num)
  have he : (fun x => ‖MathPhys.L2.realMultiplier (multiplierGraphWeight m) μ (multiplierGraphInput hm u) x‖ ^ 2) =ᵐ[μ]
      (fun x => ‖(u : Lp H 2 μ) x‖ ^ 2+‖MathPhys.L2.realMultiplier m μ u x‖ ^ 2) := by
    filter_upwards [MathPhys.L2.realMultiplier_ae (multiplierGraphWeight m) (multiplierGraphInput hm u),
      MathPhys.L2.realMultiplier_ae m u] with x hw hm
    rw [← hw,← hm]
    exact graphWeight_pointwise (m x) ((u : Lp H 2 μ) x)
  calc
    _ = ∫ x, ‖MathPhys.L2.realMultiplier (multiplierGraphWeight m) μ (multiplierGraphInput hm u) x‖ ^ 2 ∂μ :=
      MathPhys.L2.norm_sq (𝕜 := ℂ) _
    _ = ∫ x, ‖(u : Lp H 2 μ) x‖ ^ 2+‖MathPhys.L2.realMultiplier m μ u x‖ ^ 2 ∂μ := integral_congr_ae he
    _ = (∫ x, ‖(u : Lp H 2 μ) x‖ ^ 2 ∂μ)+(∫ x, ‖MathPhys.L2.realMultiplier m μ u x‖ ^ 2 ∂μ) := integral_add hiu him
    _ = _ := by rw [← MathPhys.L2.norm_sq (𝕜 := ℂ),← MathPhys.L2.norm_sq (𝕜 := ℂ)]

end GraphNorms

end WeakCoupling.Analysis
