module

public import WeakCoupling.Energy.Basic

/-!
# The free operator and its graph norm

Weighted sector coordinates construct the maximal free fiber operator and its complete
graph space. The graph and operator domain are characterized by almost-everywhere
multiplication with the free symbol, together with square summability of the resulting
sectors.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace WeakCoupling.Energy

theorem graphWeight_permutation (P : Fock.Momentum) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    Froehlich.Fiber.graphWeight P n (fun i => k (τ i)) = Froehlich.Fiber.graphWeight P n k := by
  simp only [Froehlich.Fiber.graphWeight, Froehlich.Fiber.freeSymbol_permutation]

theorem graphWeight_zero (P : Fock.Momentum) (k : Fock.Configuration 0) :
    Froehlich.Fiber.graphWeight P 0 k = Real.sqrt (1 + (‖P‖ ^ 2) ^ 2) := by
  simp [Froehlich.Fiber.graphWeight, Froehlich.Fiber.freeSymbol, Fock.sectorMomentum]

/-- Exact agreement with the multiplier's graph-weight construction. -/
theorem graphWeight_eq_multiplierGraphWeight (P : Fock.Momentum) (n : ℕ) :
    Froehlich.Fiber.graphWeight P n = Analysis.multiplierGraphWeight (Froehlich.Fiber.freeSymbol P n) := rfl

theorem graphWeight_maximal_domain (P : Fock.Momentum) (n : ℕ) :
    (MathPhys.L2.realMultiplier (H := ℂ) (Froehlich.Fiber.graphWeight P n)
      (Fock.sectorMeasure n)).domain =
      (MathPhys.L2.realMultiplier (H := ℂ) (Froehlich.Fiber.freeSymbol P n)
        (Fock.sectorMeasure n)).domain :=
  Analysis.multiplierGraphWeight_domain (Froehlich.Fiber.freeSymbol_measurable P n)

theorem graphWeightInvariant (P : Fock.Momentum) (n : ℕ) :
    Analysis.WeightInvariant (Fock.symmetricSector n)
      (Froehlich.Fiber.graphWeight_measurable P n) (Froehlich.Fiber.one_le_graphWeight P n) :=
  Analysis.weightInvariant_of_functional (Froehlich.Fiber.one_le_graphWeight P n)
    (symmetricWeight_functionalInvariant n (Froehlich.Fiber.graphWeight_measurable P n)
      (fun τ k => graphWeight_permutation P n τ k))

def sectorGraphEmbedding (P : Fock.Momentum) : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => (((Real.sqrt (1 + (‖P‖ ^ 2) ^ 2))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => Analysis.restrictedReciprocal (graphWeightInvariant P (n+1))

theorem sectorGraphEmbedding_norm (P : Fock.Momentum) (n : ℕ) :
    ‖sectorGraphEmbedding P n‖ ≤ 1 := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(((Real.sqrt (1 + (‖P‖ ^ 2) ^ 2))⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    apply inv_le_one_of_one_le₀
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (‖P‖ ^ 2)]
  | succ n =>
    exact Analysis.restrictedWeightEmbedding_norm (graphWeightInvariant P (n+1))

def GraphSpace (_P : Fock.Momentum) := Fock.Space
instance (P : Fock.Momentum) : NormedAddCommGroup (GraphSpace P) :=
  inferInstanceAs (NormedAddCommGroup Fock.Space)
instance (P : Fock.Momentum) : InnerProductSpace ℂ (GraphSpace P) :=
  inferInstanceAs (InnerProductSpace ℂ Fock.Space)
instance (P : Fock.Momentum) : CompleteSpace (GraphSpace P) :=
  inferInstanceAs (CompleteSpace Fock.Space)

def graphCoordinates (P : Fock.Momentum) : GraphSpace P ≃ₗᵢ[ℂ] Fock.Space :=
  LinearIsometryEquiv.refl ℂ Fock.Space

def graphEmbedding (P : Fock.Momentum) : GraphSpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (sectorGraphEmbedding P) zero_le_one
    (sectorGraphEmbedding_norm P)).comp (graphCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem graphEmbedding_apply (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    graphEmbedding P x n = sectorGraphEmbedding P n (graphCoordinates P x n) := rfl

theorem graphEmbedding_opNorm (P : Fock.Momentum) : ‖graphEmbedding P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖lp.diagonalMap (sectorGraphEmbedding P) zero_le_one (sectorGraphEmbedding_norm P)
    (graphCoordinates P x)‖ ≤ 1 * ‖x‖
  have h := lp.diagonalMap_norm_le (sectorGraphEmbedding P) zero_le_one
    (sectorGraphEmbedding_norm P) (graphCoordinates P x)
  simpa only [LinearIsometryEquiv.norm_map] using h

section DirectSumWeightedGraph
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  (G : ∀ n, Analysis.WeightedGraph (E n) (E n))

/-- Assemble sector graph records into the maximal partial direct sum. -/
def sectorWeightPartial (n : ℕ) : E n →ₗ.[ℂ] E n where
  domain := (G n).domain
  toFun := (G n).product

def sumGraphEmbedding : lp E 2 →L[ℂ] lp E 2 :=
  lp.diagonalMap (fun n => (G n).embedding) zero_le_one
    (fun n => (G n).embedding_norm_le)

theorem sectorWeight_embedding (n : ℕ) (x : E n) :
    sectorWeightPartial G n ⟨(G n).embedding x, (G n).embedding_mem x⟩ = x :=
  (G n).product_embedding x

theorem sumGraphEmbedding_injective : Function.Injective (sumGraphEmbedding G) := by
  intro x y h
  apply lp.ext
  funext n
  apply (G n).embedding_injective
  exact congrArg (fun z : lp E 2 => z n) h

theorem sumGraphEmbedding_range : Set.range (sumGraphEmbedding G) =
    ((lp.directSum (E := E) (sectorWeightPartial G)).domain : Set (lp E 2)) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    apply (lp.directSum (E := E) (sectorWeightPartial G)).mem_domain_of_mem_graph (y := x)
    rw [lp.directSum_graph_iff]
    intro n
    have h := (sectorWeightPartial G n).mem_graph
      ⟨(G n).embedding (x n), (G n).embedding_mem (x n)⟩
    rw [sectorWeight_embedding] at h
    exact h
  · intro hu
    refine ⟨lp.directSum (E := E) (sectorWeightPartial G) ⟨u, hu⟩, ?_⟩
    apply lp.ext
    funext n
    change (G n).embedding (lp.directSum (E := E) (sectorWeightPartial G) ⟨u,hu⟩ n) = u n
    rw [lp.directSum_apply]
    exact (G n).embedding_product _

theorem sumGraphEmbedding_dense : DenseRange (sumGraphEmbedding G) := by
  change Dense (Set.range (sumGraphEmbedding G))
  rw [sumGraphEmbedding_range]
  apply lp.directSum_dense
  intro n
  have hr : Set.range (G n).embedding = ((G n).domain : Set (E n)) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩; exact (G n).embedding_mem x
    · intro hu; exact ⟨(G n).product ⟨u, hu⟩, (G n).embedding_product _⟩
  have hd := (G n).embedding_dense
  change Dense (Set.range (G n).embedding) at hd
  rw [hr] at hd
  exact hd
end DirectSumWeightedGraph

def vacuumGraphWeight (P : Fock.Momentum) : ℝ := Real.sqrt (1 + (‖P‖ ^ 2) ^ 2)

theorem vacuumGraphWeight_ne_zero (P : Fock.Momentum) : vacuumGraphWeight P ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by positivity))

def vacuumGraphRecord (P : Fock.Momentum) : Analysis.WeightedGraph ℂ ℂ where
  domain := ⊤
  embedding := sectorGraphEmbedding P 0
  embedding_injective := by
    change Function.Injective (fun z : ℂ => (((vacuumGraphWeight P)⁻¹ : ℝ) : ℂ) * z)
    intro x y h
    exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero (vacuumGraphWeight_ne_zero P)) h
  embedding_norm_le := sectorGraphEmbedding_norm P 0
  embedding_dense := by
    apply Function.Surjective.denseRange
    intro z
    refine ⟨(vacuumGraphWeight P : ℂ) * z, ?_⟩
    change (((vacuumGraphWeight P)⁻¹ : ℝ) : ℂ) * ((vacuumGraphWeight P : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (vacuumGraphWeight_ne_zero P)]
    simp
  product :=
    { toFun := fun z => (vacuumGraphWeight P : ℂ) * (z : ℂ)
      map_add' := by intros; simp [mul_add]
      map_smul' := by intros; simp [smul_eq_mul]; ring }
  embedding_mem := fun _ => Submodule.mem_top
  product_embedding := by
    intro z
    change (vacuumGraphWeight P : ℂ) * ((((vacuumGraphWeight P)⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (vacuumGraphWeight_ne_zero P)]
    simp
  embedding_product := by
    intro z
    change (((vacuumGraphWeight P)⁻¹ : ℝ) : ℂ) *
      ((vacuumGraphWeight P : ℂ) * (z : ℂ)) = (z : ℂ)
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (vacuumGraphWeight_ne_zero P)]
    simp

def sectorGraphRecord (P : Fock.Momentum) : ∀ n,
    Analysis.WeightedGraph (Fock.Sector n) (Fock.Sector n)
  | 0 => vacuumGraphRecord P
  | n+1 => Analysis.restrictedWeightedGraph (graphWeightInvariant P (n+1))

def graphWeightOperator (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  lp.directSum (E := Fock.Sector) (sectorWeightPartial (sectorGraphRecord P))

theorem graphEmbedding_eq_sum (P : Fock.Momentum) (x : GraphSpace P) :
    graphEmbedding P x = sumGraphEmbedding (sectorGraphRecord P) (graphCoordinates P x) := by
  apply lp.ext
  funext n
  cases n <;> rfl

theorem graphEmbedding_injective (P : Fock.Momentum) : Function.Injective (graphEmbedding P) := by
  intro x y h
  apply (graphCoordinates P).injective
  apply sumGraphEmbedding_injective (sectorGraphRecord P)
  simpa only [← graphEmbedding_eq_sum] using h

theorem graphEmbedding_range (P : Fock.Momentum) : Set.range (graphEmbedding P) =
    ((graphWeightOperator P).domain : Set Fock.Space) := by
  have hr : Set.range (graphEmbedding P) = Set.range (sumGraphEmbedding (sectorGraphRecord P)) := by
    ext u
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨graphCoordinates P x, (graphEmbedding_eq_sum P x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(graphCoordinates P).symm x, by rw [graphEmbedding_eq_sum, LinearIsometryEquiv.apply_symm_apply]⟩
  rw [hr]
  exact sumGraphEmbedding_range (sectorGraphRecord P)

theorem graphEmbedding_dense (P : Fock.Momentum) : DenseRange (graphEmbedding P) := by
  change Dense (Set.range (graphEmbedding P))
  rw [graphEmbedding_range]
  have h := sumGraphEmbedding_dense (sectorGraphRecord P)
  change Dense (Set.range (sumGraphEmbedding (sectorGraphRecord P))) at h
  rw [sumGraphEmbedding_range] at h
  exact h

def normalizedFreeFunction (t : ℝ) : ℂ := (t / Real.sqrt (1+t^2) : ℝ)

theorem normalizedFreeFunction_measurable : Measurable normalizedFreeFunction := by
  unfold normalizedFreeFunction
  fun_prop

theorem normalizedFreeFunction_bound (t : ℝ) : ‖normalizedFreeFunction t‖ ≤ 1 := by
  have hr : 0 < Real.sqrt (1+t^2) := Real.sqrt_pos.mpr (by positivity)
  rw [normalizedFreeFunction, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr (Real.abs_le_sqrt (by nlinarith))

def sectorGraphAction (P : Fock.Momentum) : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => normalizedFreeFunction (‖P‖^2) • ContinuousLinearMap.id ℂ ℂ
  | n+1 =>
    ((MathPhys.L2.boundedMultiplier (normalizedFreeFunction ∘ Froehlich.Fiber.freeSymbol P (n+1))
      (normalizedFreeFunction_measurable.comp (Froehlich.Fiber.freeSymbol_measurable P (n+1)))
      (Eventually.of_forall (fun k => normalizedFreeFunction_bound (Froehlich.Fiber.freeSymbol P (n+1) k)))).comp
        (Fock.symmetricSector (n+1)).toSubmodule.subtypeL).codRestrict
      (Fock.symmetricSector (n+1)).toSubmodule
      (fun u => symmetricWeight_functionalInvariant (n+1) (Froehlich.Fiber.freeSymbol_measurable P (n+1))
        (fun τ k => Froehlich.Fiber.freeSymbol_permutation P (n+1) τ k)
        normalizedFreeFunction normalizedFreeFunction_measurable normalizedFreeFunction_bound u)

theorem sectorGraphAction_norm (P : Fock.Momentum) (n : ℕ) : ‖sectorGraphAction P n‖ ≤ 1 := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖normalizedFreeFunction (‖P‖^2) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (normalizedFreeFunction_bound _) (norm_nonneg _)
  | succ n =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖MathPhys.L2.boundedMultiplier (normalizedFreeFunction ∘ Froehlich.Fiber.freeSymbol P (n+1))
      (normalizedFreeFunction_measurable.comp (Froehlich.Fiber.freeSymbol_measurable P (n+1)))
      (Eventually.of_forall (fun k => normalizedFreeFunction_bound (Froehlich.Fiber.freeSymbol P (n+1) k)))
      (Fock.sectorInclusion n u)‖ ≤ 1 * ‖Fock.sectorInclusion n u‖
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [MathPhys.L2.boundedMultiplier_ae
      (normalizedFreeFunction ∘ Froehlich.Fiber.freeSymbol P (n+1))
      (normalizedFreeFunction_measurable.comp (Froehlich.Fiber.freeSymbol_measurable P (n+1)))
      (Eventually.of_forall (fun k => normalizedFreeFunction_bound (Froehlich.Fiber.freeSymbol P (n+1) k)))
      (Fock.sectorInclusion n u)] with k hk
    rw [← hk, norm_smul]
    exact mul_le_mul_of_nonneg_right (normalizedFreeFunction_bound _) (norm_nonneg _)

/-- The free multiplier applied to a graph-coordinate vector. -/
def freeActionOnGraph (P : Fock.Momentum) : GraphSpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (sectorGraphAction P) zero_le_one (sectorGraphAction_norm P)).comp
    (graphCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem graphEmbedding_reciprocal_ae (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    (fun k => (((Froehlich.Fiber.graphWeight P n k)⁻¹ : ℝ) : ℂ) •
      physicalSector n (graphCoordinates P x n) k) =ᵐ[Fock.sectorMeasure n]
        physicalSector n (graphEmbedding P x n) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae (graphCoordinates P x 0),
      Fock.vacuumEmbedding_ae (graphEmbedding P x 0)] with k hx hu
    change (((Froehlich.Fiber.graphWeight P 0 k)⁻¹ : ℝ) : ℂ) •
      Fock.vacuumEmbedding (graphCoordinates P x 0) k =
        Fock.vacuumEmbedding (graphEmbedding P x 0) k
    rw [hx, hu, graphWeight_zero]
    rfl
  | succ n =>
    exact MathPhys.L2.boundedMultiplier_ae
      (fun k => (((Froehlich.Fiber.graphWeight P (n+1) k)⁻¹ : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (Froehlich.Fiber.graphWeight_measurable P (n+1)).inv)
      (MathPhys.WeightedL2.reciprocal_bound (Froehlich.Fiber.one_le_graphWeight P (n+1)))
      (physicalSector (n+1) (graphCoordinates P x (n+1)))

theorem graphEmbedding_weighted_ae (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    (fun k => (Froehlich.Fiber.graphWeight P n k : ℂ) •
      physicalSector n (graphEmbedding P x n) k) =ᵐ[Fock.sectorMeasure n]
        physicalSector n (graphCoordinates P x n) := by
  filter_upwards [graphEmbedding_reciprocal_ae P x n] with k hk
  rw [← hk, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_graphWeight P n k)))]
  simp

theorem freeActionOnGraph_ae (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (graphEmbedding P x n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (freeActionOnGraph P x n) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae (graphEmbedding P x 0),
      Fock.vacuumEmbedding_ae (freeActionOnGraph P x 0)] with k hu hv
    change (Froehlich.Fiber.freeSymbol P 0 k : ℂ) * Fock.vacuumEmbedding (graphEmbedding P x 0) k =
      Fock.vacuumEmbedding (freeActionOnGraph P x 0) k
    rw [hu, hv]
    let z : ℂ := graphCoordinates P x 0
    change (Froehlich.Fiber.freeSymbol P 0 k : ℂ) *
      ((((Real.sqrt (1+(‖P‖^2)^2))⁻¹ : ℝ) : ℂ) * z) =
        normalizedFreeFunction (‖P‖^2) * z
    simp [Froehlich.Fiber.freeSymbol, Fock.sectorMomentum, normalizedFreeFunction, div_eq_mul_inv, mul_assoc]
  | succ n =>
    have ha := MathPhys.L2.boundedMultiplier_ae
      (normalizedFreeFunction ∘ Froehlich.Fiber.freeSymbol P (n+1))
      (normalizedFreeFunction_measurable.comp (Froehlich.Fiber.freeSymbol_measurable P (n+1)))
      (Eventually.of_forall (fun k => normalizedFreeFunction_bound (Froehlich.Fiber.freeSymbol P (n+1) k)))
      (physicalSector (n+1) (graphCoordinates P x (n+1)))
    filter_upwards [graphEmbedding_reciprocal_ae P x (n+1), ha] with k hu hv
    change _ = MathPhys.L2.boundedMultiplier
      (normalizedFreeFunction ∘ Froehlich.Fiber.freeSymbol P (n+1))
      (normalizedFreeFunction_measurable.comp (Froehlich.Fiber.freeSymbol_measurable P (n+1)))
      (Eventually.of_forall (fun k => normalizedFreeFunction_bound (Froehlich.Fiber.freeSymbol P (n+1) k)))
      (physicalSector (n+1) (graphCoordinates P x (n+1))) k
    rw [← hu, ← hv, smul_smul]
    congr 1
    simp [normalizedFreeFunction, Froehlich.Fiber.graphWeight, div_eq_mul_inv]

def freeGraphSectorInput (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    (MathPhys.L2.realMultiplier (H := ℂ) (Froehlich.Fiber.freeSymbol P n) (Fock.sectorMeasure n)).domain :=
  ⟨physicalSector n (graphEmbedding P x n),
    ⟨physicalSector n (freeActionOnGraph P x n), freeActionOnGraph_ae P x n⟩⟩

theorem graph_norm_sector (P : Fock.Momentum) (x : GraphSpace P) (n : ℕ) :
    ‖graphCoordinates P x n‖ ^ 2 =
      ‖graphEmbedding P x n‖ ^ 2 + ‖freeActionOnGraph P x n‖ ^ 2 := by
  let u := freeGraphSectorInput P x n
  let q := Analysis.multiplierGraphInput (Froehlich.Fiber.freeSymbol_measurable P n) u
  have h := Analysis.multiplierGraphWeight_norm_sq (Froehlich.Fiber.freeSymbol_measurable P n) u
  have hf : MathPhys.L2.realMultiplier (Froehlich.Fiber.freeSymbol P n) (Fock.sectorMeasure n) u =
      physicalSector n (freeActionOnGraph P x n) := by
    apply Lp.ext
    exact (MathPhys.L2.realMultiplier_ae (Froehlich.Fiber.freeSymbol P n) u).symm.trans (freeActionOnGraph_ae P x n)
  have hq : MathPhys.L2.realMultiplier (Froehlich.Fiber.graphWeight P n) (Fock.sectorMeasure n) q =
      physicalSector n (graphCoordinates P x n) := by
    apply Lp.ext
    exact (MathPhys.L2.realMultiplier_ae (Froehlich.Fiber.graphWeight P n) q).symm.trans
      (graphEmbedding_weighted_ae P x n)
  change ‖MathPhys.L2.realMultiplier (Froehlich.Fiber.graphWeight P n) (Fock.sectorMeasure n) q‖ ^ 2 =
    ‖physicalSector n (graphEmbedding P x n)‖ ^ 2 +
      ‖MathPhys.L2.realMultiplier (Froehlich.Fiber.freeSymbol P n) (Fock.sectorMeasure n) u‖ ^ 2 at h
  rw [hq, hf] at h
  simpa only [LinearIsometry.norm_map] using h

theorem graph_norm_identity (P : Fock.Momentum) (x : GraphSpace P) :
    ‖x‖ ^ 2 = ‖graphEmbedding P x‖ ^ 2 + ‖freeActionOnGraph P x‖ ^ 2 := by
  have hu := (Analysis.memℓp_two_iff_sq _).mp (graphEmbedding P x).property
  have hv := (Analysis.memℓp_two_iff_sq _).mp (freeActionOnGraph P x).property
  rw [← (graphCoordinates P).norm_map x, Fock.norm_sq_eq_tsum,
    Fock.norm_sq_eq_tsum, Fock.norm_sq_eq_tsum]
  simp_rw [graph_norm_sector]
  exact Summable.tsum_add hu hv

theorem sectorGraphAction_ae (P : Fock.Momentum) (n : ℕ) (x : Fock.Sector n) :
    (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (sectorGraphEmbedding P n x) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (sectorGraphAction P n x) := by
  have h := freeActionOnGraph_ae P ((graphCoordinates P).symm (lp.single 2 n x)) n
  change (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) •
    physicalSector n (sectorGraphEmbedding P n ((lp.single 2 n x) n)) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (sectorGraphAction P n ((lp.single 2 n x) n)) at h
  simpa only [lp.single_apply_self] using h

theorem sectorGraph_norm_identity (P : Fock.Momentum) (n : ℕ) (x : Fock.Sector n) :
    ‖x‖ ^ 2 = ‖sectorGraphEmbedding P n x‖ ^ 2 + ‖sectorGraphAction P n x‖ ^ 2 := by
  have h := graph_norm_sector P ((graphCoordinates P).symm (lp.single 2 n x)) n
  change ‖(lp.single 2 n x) n‖ ^ 2 =
    ‖sectorGraphEmbedding P n ((lp.single 2 n x) n)‖ ^ 2 +
      ‖sectorGraphAction P n ((lp.single 2 n x) n)‖ ^ 2 at h
  simpa only [lp.single_apply_self] using h

theorem graphEmbedding_mem_domain (P : Fock.Momentum) (x : GraphSpace P) :
    graphEmbedding P x ∈ (graphWeightOperator P).domain := by
  exact (graphEmbedding_range P).subset ⟨x, rfl⟩

theorem graphEmbedding_product (P : Fock.Momentum) (u : (graphWeightOperator P).domain) :
    graphEmbedding P ((graphCoordinates P).symm (graphWeightOperator P u)) = (u : Fock.Space) := by
  rw [graphEmbedding_eq_sum, LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext n
  change (sectorGraphRecord P n).embedding
    (lp.directSum (E := Fock.Sector) (sectorWeightPartial (sectorGraphRecord P)) u n) =
      (u : Fock.Space) n
  let u₀ : (lp.directSum (E := Fock.Sector)
      (sectorWeightPartial (sectorGraphRecord P))).domain := ⟨(u : Fock.Space), u.property⟩
  have he := (lp.directSum_apply (E := Fock.Sector)
    (sectorWeightPartial (sectorGraphRecord P)) u₀ n).symm
  have hp := (sectorGraphRecord P n).embedding_product
    (lp.directSumInput (E := Fock.Sector) (sectorWeightPartial (sectorGraphRecord P)) u₀ n)
  exact (congrArg (sectorGraphRecord P n).embedding he).symm.trans hp

/-- The free fiber multiplier on its maximal graph domain. -/
def freeOperator (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space where
  domain := (graphWeightOperator P).domain
  toFun := (freeActionOnGraph P).toLinearMap.comp
    ((graphCoordinates P).symm.toLinearMap.comp (graphWeightOperator P).toFun)

theorem freeOperator_ae (P : Fock.Momentum) (u : (freeOperator P).domain) (n : ℕ) :
    (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n ((u : Fock.Space) n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (freeOperator P u n) := by
  let u₀ : (graphWeightOperator P).domain := ⟨(u : Fock.Space), u.property⟩
  have h := freeActionOnGraph_ae P ((graphCoordinates P).symm (graphWeightOperator P u₀)) n
  rw [graphEmbedding_product P u₀] at h
  exact h

theorem freeOperator_graph_norm (P : Fock.Momentum) (u : (freeOperator P).domain) :
    ‖graphWeightOperator P u‖ ^ 2 = ‖(u : Fock.Space)‖ ^ 2 + ‖freeOperator P u‖ ^ 2 := by
  let u₀ : (graphWeightOperator P).domain := ⟨(u : Fock.Space), u.property⟩
  have h := graph_norm_identity P ((graphCoordinates P).symm (graphWeightOperator P u₀))
  rw [graphEmbedding_product P u₀, LinearIsometryEquiv.norm_map] at h
  exact h

theorem sectorGraphRecord_embedding (P : Fock.Momentum) (n : ℕ) :
    (sectorGraphRecord P n).embedding = sectorGraphEmbedding P n := by
  cases n <;> rfl

def maximalFreeSectorInput (P : Fock.Momentum) (u v : Fock.Space)
    (h : ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (v n)) (n : ℕ) : (sectorWeightPartial (sectorGraphRecord P) n).domain := by
  cases n with
  | zero =>
    change (⊤ : Submodule ℂ ℂ)
    exact ⟨(show ℂ from u 0), Submodule.mem_top⟩
  | succ n =>
    change Analysis.restrictedWeightDomain (Fock.symmetricSector (n+1))
      (Froehlich.Fiber.graphWeight P (n+1))
    refine ⟨u (n+1), ?_⟩
    change physicalSector (n+1) (u (n+1)) ∈
      (MathPhys.L2.realMultiplier (H := ℂ) (Froehlich.Fiber.graphWeight P (n+1))
        (Fock.sectorMeasure (n+1))).domain
    rw [graphWeight_maximal_domain]
    exact ⟨physicalSector (n+1) (v (n+1)), h (n+1)⟩

theorem maximalFreeSectorInput_coe (P : Fock.Momentum) (u v : Fock.Space)
    (h : ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (v n)) (n : ℕ) :
    (maximalFreeSectorInput P u v h n : Fock.Sector n) = u n := by
  cases n <;> rfl

theorem maximalFreeSectorInput_norm (P : Fock.Momentum) (u v : Fock.Space)
    (h : ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (v n)) (n : ℕ) :
    ‖(sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)‖ ^ 2 =
      ‖u n‖ ^ 2 + ‖v n‖ ^ 2 := by
  have he := (sectorGraphRecord P n).embedding_product (maximalFreeSectorInput P u v h n)
  rw [sectorGraphRecord_embedding, maximalFreeSectorInput_coe] at he
  have ha : sectorGraphAction P n
      ((sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)) = v n := by
    apply (physicalSector n).injective
    apply Lp.ext
    have hq := sectorGraphAction_ae P n
      ((sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n))
    rw [he] at hq
    exact hq.symm.trans (h n)
  have hn := sectorGraph_norm_identity P n
    ((sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n))
  rw [he, ha] at hn
  exact hn

/-- The domain is exactly the maximal free multiplier domain with a square-summable
canonical output. No finite-particle or support restriction is imposed. -/
theorem freeOperator_domain_iff (P : Fock.Momentum) (u : Fock.Space) :
    u ∈ (freeOperator P).domain ↔ ∃ v : Fock.Space,
      ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        physicalSector n (v n) := by
  constructor
  · intro hu
    exact ⟨freeOperator P ⟨u,hu⟩, freeOperator_ae P ⟨u,hu⟩⟩
  · rintro ⟨v, h⟩
    have hs : Summable (fun n =>
        ‖(sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)‖ ^ 2) := by
      simp_rw [maximalFreeSectorInput_norm]
      exact ((Analysis.memℓp_two_iff_sq _).mp u.property).add
        ((Analysis.memℓp_two_iff_sq _).mp v.property)
    let z : Fock.Space := Analysis.squareSumVector
      (fun n => (sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)) hs
    change u ∈ (lp.directSum (E := Fock.Sector)
      (sectorWeightPartial (sectorGraphRecord P))).domain
    apply (lp.directSum (E := Fock.Sector) (sectorWeightPartial (sectorGraphRecord P))).mem_domain_of_mem_graph (y := z)
    rw [lp.directSum_graph_iff]
    intro n
    change (u n, (sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)) ∈
      (sectorWeightPartial (sectorGraphRecord P) n).graph
    have hm := (sectorWeightPartial (sectorGraphRecord P) n).mem_graph
      (maximalFreeSectorInput P u v h n)
    change ((maximalFreeSectorInput P u v h n : Fock.Sector n),
      (sectorGraphRecord P n).product (maximalFreeSectorInput P u v h n)) ∈
        (sectorWeightPartial (sectorGraphRecord P) n).graph at hm
    rw [maximalFreeSectorInput_coe] at hm
    exact hm

theorem freeOperator_domain_action_iff (P : Fock.Momentum) (u v : Fock.Space) :
    (∃ hu : u ∈ (freeOperator P).domain, freeOperator P ⟨u,hu⟩ = v) ↔
      ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        physicalSector n (v n) := by
  constructor
  · rintro ⟨hu, rfl⟩
    exact freeOperator_ae P ⟨u,hu⟩
  · intro h
    have hu := (freeOperator_domain_iff P u).mpr ⟨v,h⟩
    refine ⟨hu, ?_⟩
    apply lp.ext
    funext n
    apply (physicalSector n).injective
    apply Lp.ext
    exact (freeOperator_ae P ⟨u,hu⟩ n).symm.trans (h n)

end WeakCoupling.Energy
