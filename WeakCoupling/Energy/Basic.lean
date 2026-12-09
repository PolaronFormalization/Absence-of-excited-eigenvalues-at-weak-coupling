module

public import WeakCoupling.Fock.CoordinateMaps
public import MathPhys.Analysis.Operators.DirectSum
public import MathPhys
public import WeakCoupling.Analysis.L2.Translation
public import WeakCoupling.Fock.Bochner.Coordinates
public import WeakCoupling.Analysis.Forms.Completion
public import WeakCoupling.Analysis.L2.RealMultiplier
public import WeakCoupling.Analysis.HilbertSum.Weighted

public import Froehlich.Fiber.Energy

/-!
# Energy spaces for the fibers

The free fiber energy defines a weighted embedding of its energy space into Fock space.
Sectorwise multiplication by the energy weight gives the inverse on its dense range, and
the squared energy norm is the physical free energy plus the squared Hilbert norm.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace WeakCoupling.Energy

/-- A symmetric weight preserves the symmetric subspace under all bounded
Borel functions of that weight. This gives the invariant subspace used by the weighted-space construction. -/
theorem symmetricWeight_functionalInvariant (n : ℕ) {w : Fock.Configuration n → ℝ}
    (hw : Measurable w)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, w (fun i => k (τ i)) = w k) :
    Analysis.FunctionalWeightInvariant (Fock.symmetricSector n) hw := by
  intro a ha c hc u
  apply (Fock.symmetricSector_mem_iff n _).mpr
  intro τ
  have hsymm := (Fock.symmetricSector_mem_iff n _).mp u.property τ
  have hm := MathPhys.L2.boundedMultiplier_ae (a ∘ w) (ha.comp hw)
    (Eventually.of_forall (fun k => hc (w k))) (u : Fock.AmbientSector n)
  filter_upwards [hm,
    (Fock.permute_preserving n τ).quasiMeasurePreserving.ae hm,
    hsymm] with k hout hin hs
  simp only [Fock.permute_eq] at hin
  rw [← hin, ← hout]
  simp only [Function.comp_apply]
  rw [hp τ k, hs]

theorem weightInvariant (P : Fock.Momentum) (n : ℕ) :
    Analysis.WeightInvariant (Fock.symmetricSector n)
      (Froehlich.Fiber.energyWeight_measurable P n) (Froehlich.Fiber.one_le_energyWeight P n) :=
  Analysis.weightInvariant_of_functional (Froehlich.Fiber.one_le_energyWeight P n)
    (symmetricWeight_functionalInvariant n (Froehlich.Fiber.energyWeight_measurable P n)
      (fun τ k => Froehlich.Fiber.energyWeight_permutation P n τ k))

/-- Reciprocal weight on each Fock sector, with the scalar vacuum explicit. -/
def sectorEmbedding (P : Fock.Momentum) : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n + 1 => Analysis.restrictedReciprocal (weightInvariant P (n+1))

theorem sectorEmbedding_norm (P : Fock.Momentum) (n : ℕ) :
    ‖sectorEmbedding P n‖ ≤ 1 := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    change ‖(((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) • z‖ ≤ 1 * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
    apply inv_le_one_of_one_le₀
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖P‖]
  | succ n => exact Analysis.restrictedWeightEmbedding_norm (weightInvariant P (n+1))

def embedding (P : Fock.Momentum) : EnergySpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (sectorEmbedding P) zero_le_one
    (sectorEmbedding_norm P)).comp
      (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem embedding_apply (P : Fock.Momentum) (x : EnergySpace P) (n : ℕ) :
    embedding P x n = sectorEmbedding P n (Froehlich.Fiber.energyCoordinates P x n) := rfl

theorem embedding_opNorm (P : Fock.Momentum) : ‖embedding P‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖lp.diagonalMap (sectorEmbedding P) zero_le_one
    (sectorEmbedding_norm P) (Froehlich.Fiber.energyCoordinates P x)‖ ≤ 1 * ‖x‖
  have h := lp.diagonalMap_norm_le (sectorEmbedding P) zero_le_one
    (sectorEmbedding_norm P) (Froehlich.Fiber.energyCoordinates P x)
  simpa only [LinearIsometryEquiv.norm_map] using h

theorem vacuumEnergyWeight_ne_zero (P : Fock.Momentum) : Real.sqrt (1 + ‖P‖ ^ 2) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by positivity))

theorem sectorEmbedding_injective (P : Fock.Momentum) (n : ℕ) :
    Function.Injective (sectorEmbedding P n) := by
  cases n with
  | zero =>
    change Function.Injective (fun z : ℂ =>
      (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * z)
    intro x y h
    exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero (vacuumEnergyWeight_ne_zero P)) h
  | succ n => exact Analysis.restrictedWeightEmbedding_injective (weightInvariant P (n+1))

theorem embedding_injective (P : Fock.Momentum) : Function.Injective (embedding P) := by
  intro x y h
  apply (Froehlich.Fiber.energyCoordinates P).injective
  apply lp.ext
  funext n
  apply sectorEmbedding_injective P n
  exact congrArg (fun u : Fock.Space => u n) h

/-- Maximal sector multiplication by the energy weight. -/
def sectorWeightOperator (P : Fock.Momentum) :
    ∀ n, Fock.Sector n →ₗ.[ℂ] Fock.Sector n
  | 0 => (((Real.sqrt (1 + ‖P‖ ^ 2) : ℝ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).toPMap ⊤
  | n+1 =>
    { domain := Analysis.restrictedWeightDomain (Fock.symmetricSector (n+1))
        (Froehlich.Fiber.energyWeight P (n+1))
      toFun := Analysis.restrictedWeightProduct (weightInvariant P (n+1)) }

def sectorInput (P : Fock.Momentum) (n : ℕ) (x : Fock.Sector n) :
    (sectorWeightOperator P n).domain := by
  cases n with
  | zero =>
    change ℂ at x
    change (⊤ : Submodule ℂ ℂ)
    exact ⟨sectorEmbedding P 0 x, Submodule.mem_top⟩
  | succ n => exact ⟨sectorEmbedding P (n+1) x,
      Analysis.restrictedWeightEmbedding_mem (weightInvariant P (n+1)) x⟩

theorem sectorInput_coe (P : Fock.Momentum) (n : ℕ) (x : Fock.Sector n) :
    (sectorInput P n x : Fock.Sector n) = sectorEmbedding P n x := by
  cases n <;> rfl

theorem sectorEnergyWeight_embedding (P : Fock.Momentum) (n : ℕ) (x : Fock.Sector n) :
    sectorWeightOperator P n (sectorInput P n x) = x := by
  cases n with
  | zero =>
    change ℂ at x
    change (Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) *
      ((((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * x) = x
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n => exact Analysis.restricted_product_embedding (weightInvariant P (n+1)) x

theorem sectorEmbedding_weight (P : Fock.Momentum) (n : ℕ)
    (u : (sectorWeightOperator P n).domain) :
    sectorEmbedding P n (sectorWeightOperator P n u) = (u : Fock.Sector n) := by
  cases n with
  | zero =>
    let z : ℂ := (u : Fock.Sector 0)
    change (((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n => exact Analysis.restricted_embedding_product (weightInvariant P (n+1)) u

/-- The joint maximal weighted domain requires a square-summable weighted output. -/
def weightOperator (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  lp.directSum (E := Fock.Sector) (sectorWeightOperator P)

theorem embedding_mem_domain (P : Fock.Momentum) (x : EnergySpace P) :
    embedding P x ∈ (weightOperator P).domain := by
  apply (weightOperator P).mem_domain_of_mem_graph (y := Froehlich.Fiber.energyCoordinates P x)
  change (embedding P x, Froehlich.Fiber.energyCoordinates P x) ∈
    (lp.directSum (E := Fock.Sector) (sectorWeightOperator P)).graph
  rw [lp.directSum_graph_iff]
  intro n
  have h := (sectorWeightOperator P n).mem_graph
    (sectorInput P n (Froehlich.Fiber.energyCoordinates P x n))
  rw [sectorEnergyWeight_embedding] at h
  simpa only [sectorInput_coe, embedding_apply] using h

theorem embedding_range (P : Fock.Momentum) : Set.range (embedding P) =
    ((weightOperator P).domain : Set Fock.Space) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact embedding_mem_domain P x
  · intro hu
    let z := (weightOperator P) ⟨u, hu⟩
    refine ⟨(Froehlich.Fiber.energyCoordinates P).symm z, ?_⟩
    apply lp.ext
    funext n
    change sectorEmbedding P n (Froehlich.Fiber.energyCoordinates P ((Froehlich.Fiber.energyCoordinates P).symm z) n) = u n
    rw [LinearIsometryEquiv.apply_symm_apply]
    have he := (lp.directSum_apply (E := Fock.Sector)
      (sectorWeightOperator P) ⟨u, hu⟩ n).symm
    change sectorWeightOperator P n
      (lp.directSumInput (E := Fock.Sector) (sectorWeightOperator P) ⟨u,hu⟩ n) = z n at he
    rw [← he]
    exact sectorEmbedding_weight P n _

theorem sectorWeight_domain_dense (P : Fock.Momentum) (n : ℕ) :
    Dense ((sectorWeightOperator P n).domain : Set (Fock.Sector n)) := by
  cases n with
  | zero =>
    change Dense ((⊤ : Submodule ℂ ℂ) : Set ℂ)
    simp
  | succ n =>
    have h := Analysis.restrictedWeightEmbedding_dense (weightInvariant P (n+1))
    change Dense (Set.range (Analysis.restrictedWeightEmbedding
      (weightInvariant P (n+1)))) at h
    rw [Analysis.restrictedWeightEmbedding_range] at h
    exact h

theorem embedding_dense (P : Fock.Momentum) : DenseRange (embedding P) := by
  change Dense (Set.range (embedding P))
  rw [embedding_range]
  exact lp.directSum_dense (E := Fock.Sector) (sectorWeightOperator P)
    (sectorWeight_domain_dense P)

/-- Physical representatives always use the existing vacuum/positive-sector maps. -/
def physicalSector : ∀ n, Fock.Sector n →ₗᵢ[ℂ] Fock.AmbientSector n
  | 0 => Fock.vacuumAdapter.toLinearIsometry
  | n+1 => Fock.sectorInclusion n

theorem weight_zero (P : Fock.Momentum) (k : Fock.Configuration 0) :
    Froehlich.Fiber.energyWeight P 0 k = Real.sqrt (1 + ‖P‖ ^ 2) := by
  simp [Froehlich.Fiber.energyWeight, Froehlich.Fiber.freeSymbol, Fock.sectorMomentum]

/-- Exact recovery of the weighted physical representative, including the scalar vacuum. -/
theorem embedding_weighted_ae (P : Fock.Momentum) (x : EnergySpace P) (n : ℕ) :
    (fun k => (Froehlich.Fiber.energyWeight P n k : ℂ) • physicalSector n (embedding P x n) k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (Froehlich.Fiber.energyCoordinates P x n) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae (embedding P x 0),
      Fock.vacuumEmbedding_ae (Froehlich.Fiber.energyCoordinates P x 0)] with k hu hv
    change (Froehlich.Fiber.energyWeight P 0 k : ℂ) *
      Fock.vacuumEmbedding (embedding P x 0) k =
      Fock.vacuumEmbedding (Froehlich.Fiber.energyCoordinates P x 0) k
    rw [hu, hv, weight_zero]
    let z : ℂ := Froehlich.Fiber.energyCoordinates P x 0
    change (Real.sqrt (1 + ‖P‖ ^ 2) : ℂ) *
      ((((Real.sqrt (1 + ‖P‖ ^ 2))⁻¹ : ℝ) : ℂ) * z) = z
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (vacuumEnergyWeight_ne_zero P)]
    simp
  | succ n =>
    exact Analysis.reciprocalMap_weighted_ae (Froehlich.Fiber.energyWeight_measurable P (n+1))
      (Froehlich.Fiber.one_le_energyWeight P (n+1)) (physicalSector (n+1) (Froehlich.Fiber.energyCoordinates P x (n+1)))

/-- The free fiber expectation on each physical sector. -/
def freeSectorEnergy (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) : ℝ :=
  ∫ k, Froehlich.Fiber.freeSymbol P n k * ‖physicalSector n u k‖ ^ 2 ∂Fock.sectorMeasure n

def freeEnergy (P : Fock.Momentum) (u : Fock.Space) : ℝ :=
  ∑' n, freeSectorEnergy P n (u n)

theorem freeSectorEnergy_integrable (P : Fock.Momentum) (x : EnergySpace P) (n : ℕ) :
    Integrable (fun k => Froehlich.Fiber.freeSymbol P n k *
      ‖physicalSector n (embedding P x n) k‖ ^ 2) (Fock.sectorMeasure n) := by
  have hv := (Lp.memLp (physicalSector n (Froehlich.Fiber.energyCoordinates P x n))).integrable_norm_pow
    (p := 2) (by norm_num)
  have hu := (Lp.memLp (physicalSector n (embedding P x n))).integrable_norm_pow
    (p := 2) (by norm_num)
  apply (hv.sub hu).congr
  filter_upwards [embedding_weighted_ae P x n] with k hk
  simp only [Pi.sub_apply]
  rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Froehlich.Fiber.energyWeight_sq]
  ring

theorem freeSectorEnergy_embedding (P : Fock.Momentum) (x : EnergySpace P) (n : ℕ) :
    freeSectorEnergy P n (embedding P x n) =
      ‖Froehlich.Fiber.energyCoordinates P x n‖ ^ 2 - ‖embedding P x n‖ ^ 2 := by
  let v := physicalSector n (Froehlich.Fiber.energyCoordinates P x n)
  let u := physicalSector n (embedding P x n)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)
  have he : (fun k => ‖v k‖ ^ 2 - ‖u k‖ ^ 2) =ᵐ[Fock.sectorMeasure n]
      (fun k => Froehlich.Fiber.freeSymbol P n k * ‖u k‖ ^ 2) := by
    filter_upwards [embedding_weighted_ae P x n] with k hk
    change (Froehlich.Fiber.energyWeight P n k : ℂ) • u k = v k at hk
    rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Froehlich.Fiber.energyWeight_sq]
    ring
  have h := integral_congr_ae he
  rw [integral_sub hv hu, ← MathPhys.L2.norm_sq (𝕜 := ℂ),
    ← MathPhys.L2.norm_sq (𝕜 := ℂ)] at h
  change ‖physicalSector n (Froehlich.Fiber.energyCoordinates P x n)‖ ^ 2 -
    ‖physicalSector n (embedding P x n)‖ ^ 2 = freeSectorEnergy P n (embedding P x n) at h
  simpa only [LinearIsometry.norm_map] using h.symm

theorem freeSectorEnergy_summable (P : Fock.Momentum) (x : EnergySpace P) :
    Summable (fun n => freeSectorEnergy P n (embedding P x n)) := by
  simp_rw [freeSectorEnergy_embedding]
  exact ((Analysis.memℓp_two_iff_sq _).mp (Froehlich.Fiber.energyCoordinates P x).property).sub
    ((Analysis.memℓp_two_iff_sq _).mp (embedding P x).property)

theorem embedding_norm_identity (P : Fock.Momentum) (x : EnergySpace P) :
    ‖x‖ ^ 2 = ‖embedding P x‖ ^ 2 + freeEnergy P (embedding P x) := by
  have hx := (Analysis.memℓp_two_iff_sq _).mp (Froehlich.Fiber.energyCoordinates P x).property
  have hu := (Analysis.memℓp_two_iff_sq _).mp (embedding P x).property
  have he : freeEnergy P (embedding P x) =
      ‖Froehlich.Fiber.energyCoordinates P x‖ ^ 2 - ‖embedding P x‖ ^ 2 := by
    unfold freeEnergy
    simp_rw [freeSectorEnergy_embedding]
    rw [Summable.tsum_sub hx hu, ← Fock.norm_sq_eq_tsum, ← Fock.norm_sq_eq_tsum]
  rw [he, LinearIsometryEquiv.norm_map]
  ring

end WeakCoupling.Energy
