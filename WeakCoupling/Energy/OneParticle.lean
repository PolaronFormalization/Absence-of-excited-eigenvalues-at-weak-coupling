module

public import WeakCoupling.Energy.Transport

/-!
# One-particle energy norms

The isolated one-particle energy norm and the norm inherited from the Fock energy space
have equivalent weights. Explicit coordinate changes identify their physical domains and
give bounded one-particle insertion and extraction maps.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakCoupling.Energy

def oneParticleInheritedWeight (P k : Fock.Momentum) : ℝ := Real.sqrt (2 + ‖k-P‖^2)

theorem oneParticleInheritedWeight_measurable (P : Fock.Momentum) :
    Measurable (oneParticleInheritedWeight P) := by unfold oneParticleInheritedWeight; fun_prop

theorem oneParticleWeight_comparison (P k : Fock.Momentum) :
    oneParticleWeight P k ≤ oneParticleInheritedWeight P k ∧
      oneParticleInheritedWeight P k ≤ Real.sqrt 2 * oneParticleWeight P k := by
  constructor
  · unfold oneParticleWeight oneParticleInheritedWeight
    apply Real.sqrt_le_sqrt
    linarith
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ‖k-P‖]

theorem oneParticleInheritedWeight_ge_one (P k : Fock.Momentum) : 1 ≤ oneParticleInheritedWeight P k :=
  (oneParticleWeight_ge_one P k).trans (oneParticleWeight_comparison P k).1

abbrev OneParticleInheritedSpace (P : Fock.Momentum) :=
  MathPhys.WeightedL2 ℂ (oneParticleInheritedWeight P) (volume : Measure Fock.Momentum)

def oneParticleInheritedEmbedding (P : Fock.Momentum) : OneParticleInheritedSpace P →L[ℂ] Fock.OneParticleSpace :=
  MathPhys.WeightedL2.embedding (oneParticleInheritedWeight_measurable P) (oneParticleInheritedWeight_ge_one P)

/-- Bounded scalar weighted-coordinate change on the one-particle L² space. -/
def oneParticleWeightedChange (w v : Fock.Momentum → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hb : ∀ k, w k / v k ≤ C) :
    MathPhys.WeightedL2 ℂ v volume →L[ℂ] MathPhys.WeightedL2 ℂ w volume :=
  MathPhys.L2.boundedMultiplier (C := C) (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv))
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k))

theorem oneParticleWeightedChange_intertwines
    (w v : Fock.Momentum → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hb : ∀ k, w k / v k ≤ C) (x : MathPhys.WeightedL2 ℂ v volume) :
    MathPhys.WeightedL2.embedding hw hw1 (oneParticleWeightedChange w v hw hv hw1 hv1 hb x) =
      MathPhys.WeightedL2.embedding hv hv1 x := by
  apply Lp.ext
  have hi := MathPhys.L2.boundedMultiplier_ae (C := C) (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv))
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k)) x
  filter_upwards [MathPhys.WeightedL2.product_embedding_ae hw hw1
    (oneParticleWeightedChange w v hw hv hw1 hv1 hb x),
    MathPhys.WeightedL2.product_embedding_ae hv hv1 x, hi] with k hk hl hi
  change (w k : ℂ) * _ = _ at hk
  change (v k : ℂ) * _ = _ at hl
  change ((w k / v k : ℝ) : ℂ) * (MathPhys.WeightedL2.coordinates x) k =
    (MathPhys.WeightedL2.coordinates (oneParticleWeightedChange w v hw hv hw1 hv1 hb x)) k at hi
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hw1 k))))
  rw [hk]
  change (MathPhys.WeightedL2.coordinates (oneParticleWeightedChange w v hw hv hw1 hv1 hb x)) k = _
  rw [← hi, ← hl]
  push_cast
  field_simp [ne_of_gt (zero_lt_one.trans_le (hv1 k))]

theorem oneParticleWeightedChange_norm
    (w v : Fock.Momentum → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, w k / v k ≤ C) :
    ‖oneParticleWeightedChange w v hw hv hw1 hv1 hb‖ ≤ C := by
  exact MathPhys.L2.boundedMultiplier_opNorm_le
    (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv)) hC
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k))

theorem isolatedToInherited_ratio (P k : Fock.Momentum) :
    oneParticleInheritedWeight P k / oneParticleWeight P k ≤ Real.sqrt 2 :=
  (div_le_iff₀ (zero_lt_one.trans_le (oneParticleWeight_ge_one P k))).mpr
    (oneParticleWeight_comparison P k).2

theorem inheritedToIsolated_ratio (P k : Fock.Momentum) :
    oneParticleWeight P k / oneParticleInheritedWeight P k ≤ 1 :=
  (div_le_one (zero_lt_one.trans_le (oneParticleInheritedWeight_ge_one P k))).mpr
    (oneParticleWeight_comparison P k).1

def isolatedToInherited (P : Fock.Momentum) : OneParticleSpace P →L[ℂ] OneParticleInheritedSpace P :=
  oneParticleWeightedChange _ _ (oneParticleInheritedWeight_measurable P)
    (oneParticleWeight_measurable P) (oneParticleInheritedWeight_ge_one P)
    (oneParticleWeight_ge_one P) (isolatedToInherited_ratio P)

def inheritedToIsolated (P : Fock.Momentum) : OneParticleInheritedSpace P →L[ℂ] OneParticleSpace P :=
  oneParticleWeightedChange _ _ (oneParticleWeight_measurable P)
    (oneParticleInheritedWeight_measurable P) (oneParticleWeight_ge_one P)
    (oneParticleInheritedWeight_ge_one P) (inheritedToIsolated_ratio P)

theorem isolatedToInherited_intertwines (P : Fock.Momentum) (f : OneParticleSpace P) :
    oneParticleInheritedEmbedding P (isolatedToInherited P f) = oneParticleEmbedding P f :=
  oneParticleWeightedChange_intertwines _ _ _ _ _ _ _ f

theorem inheritedToIsolated_intertwines (P : Fock.Momentum) (f : OneParticleInheritedSpace P) :
    oneParticleEmbedding P (inheritedToIsolated P f) = oneParticleInheritedEmbedding P f :=
  oneParticleWeightedChange_intertwines _ _ _ _ _ _ _ f

theorem oneParticleWeightChange_inverse (P : Fock.Momentum) :
    (inheritedToIsolated P).comp (isolatedToInherited P) = .id ℂ (OneParticleSpace P) ∧
    (isolatedToInherited P).comp (inheritedToIsolated P) = .id ℂ (OneParticleInheritedSpace P) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    apply oneParticleEmbedding_injective P
    change oneParticleEmbedding P (inheritedToIsolated P (isolatedToInherited P f)) = _
    rw [inheritedToIsolated_intertwines, isolatedToInherited_intertwines]
    rfl
  · apply ContinuousLinearMap.ext
    intro f
    apply MathPhys.WeightedL2.embedding_injective (oneParticleInheritedWeight_measurable P)
      (oneParticleInheritedWeight_ge_one P)
    change oneParticleInheritedEmbedding P (isolatedToInherited P (inheritedToIsolated P f)) = _
    rw [isolatedToInherited_intertwines, inheritedToIsolated_intertwines]
    rfl

theorem oneParticleEmbedding_ranges_eq (P : Fock.Momentum) :
    Set.range (oneParticleEmbedding P) = Set.range (oneParticleInheritedEmbedding P) := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨isolatedToInherited P x, isolatedToInherited_intertwines P x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨inheritedToIsolated P x, inheritedToIsolated_intertwines P x⟩

theorem isolatedToInherited_norm (P : Fock.Momentum) : ‖isolatedToInherited P‖ ≤ Real.sqrt 2 :=
  oneParticleWeightedChange_norm _ _ _ _ _ _ (Real.sqrt_nonneg _) _

theorem inheritedToIsolated_norm (P : Fock.Momentum) : ‖inheritedToIsolated P‖ ≤ 1 :=
  oneParticleWeightedChange_norm _ _ _ _ _ _ zero_le_one _

theorem oneParticleNorm_comparison (P : Fock.Momentum) (f : OneParticleSpace P) :
    ‖f‖^2 ≤ ‖isolatedToInherited P f‖^2 ∧ ‖isolatedToInherited P f‖^2 ≤ 2 * ‖f‖^2 := by
  have hi := congrArg (fun L : OneParticleSpace P →L[ℂ] OneParticleSpace P => L f)
    (oneParticleWeightChange_inverse P).1
  have hl : ‖f‖ ≤ ‖isolatedToInherited P f‖ := by
    calc
      _ = ‖inheritedToIsolated P (isolatedToInherited P f)‖ := congrArg norm hi.symm
      _ ≤ ‖inheritedToIsolated P‖ * ‖isolatedToInherited P f‖ := (inheritedToIsolated P).le_opNorm _
      _ ≤ 1 * ‖isolatedToInherited P f‖ :=
        mul_le_mul_of_nonneg_right (inheritedToIsolated_norm P) (norm_nonneg _)
      _ = _ := one_mul _
  have hu : ‖isolatedToInherited P f‖ ≤ Real.sqrt 2 * ‖f‖ :=
    ((isolatedToInherited P).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (isolatedToInherited_norm P) (norm_nonneg _))
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
  · have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr hu
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs

theorem weight_one (P : Fock.Momentum) (k : Fock.Configuration 1) :
    Froehlich.Fiber.energyWeight P 1 k = oneParticleInheritedWeight P (k 0) := by
  unfold Froehlich.Fiber.energyWeight Froehlich.Fiber.freeSymbol Fock.sectorMomentum oneParticleInheritedWeight
  simp only [Fin.sum_univ_one, Nat.cast_one]
  congr 1
  ring

/-- The inherited one-particle embedding is the sector-one restriction
of the full energy embedding, in the one-particle energy coordinates. -/
theorem sectorEmbedding_oneParticle (P : Fock.Momentum) (f : OneParticleInheritedSpace P) :
    sectorEmbedding P 1 (Fock.oneParticleCoordinate (MathPhys.WeightedL2.coordinates f)) =
      Fock.oneParticleCoordinate (oneParticleInheritedEmbedding P f) := by
  apply (physicalSector 1).injective
  apply Lp.ext
  have hf : physicalSector 1 (Fock.oneParticleCoordinate (MathPhys.WeightedL2.coordinates f)) =ᵐ[Fock.sectorMeasure 1]
      (fun K => MathPhys.WeightedL2.coordinates f (K 0)) := by
    change Fock.sectorInclusion 0 (Fock.oneParticleCoordinate (MathPhys.WeightedL2.coordinates f)) =ᵐ[_] _
    rw [Fock.oneParticleCoordinate_representative]
    exact Lp.coeFn_compMeasurePreserving _ Fock.oneBosonCoordinate_preserving
  have hg : physicalSector 1 (Fock.oneParticleCoordinate (oneParticleInheritedEmbedding P f)) =ᵐ[Fock.sectorMeasure 1]
      (fun K => oneParticleInheritedEmbedding P f (K 0)) := by
    change Fock.sectorInclusion 0 (Fock.oneParticleCoordinate (oneParticleInheritedEmbedding P f)) =ᵐ[_] _
    rw [Fock.oneParticleCoordinate_representative]
    exact Lp.coeFn_compMeasurePreserving _ Fock.oneBosonCoordinate_preserving
  have hw := Fock.oneBosonCoordinate_preserving.quasiMeasurePreserving.ae
    (MathPhys.WeightedL2.product_embedding_ae (oneParticleInheritedWeight_measurable P)
      (oneParticleInheritedWeight_ge_one P) f)
  filter_upwards [sectorEmbedding_weighted_ae P 1 (Fock.oneParticleCoordinate (MathPhys.WeightedL2.coordinates f)),
    hf, hg, hw] with K he hf hg hw
  simp only [smul_eq_mul] at he hw
  rw [weight_one] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (oneParticleInheritedWeight_ge_one P (K 0)))))
  calc
    _ = physicalSector 1 (Fock.oneParticleCoordinate (MathPhys.WeightedL2.coordinates f)) K := he
    _ = MathPhys.WeightedL2.coordinates f (K 0) := hf
    _ = (oneParticleInheritedWeight P (K 0) : ℂ) * oneParticleInheritedEmbedding P f (K 0) := hw.symm
    _ = _ := congrArg ((oneParticleInheritedWeight P (K 0) : ℂ) * ·) hg.symm

def oneParticleInheritedFockLift (P : Fock.Momentum) : OneParticleInheritedSpace P →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    (Fock.oneParticleInclusion.comp MathPhys.WeightedL2.coordinates.toLinearIsometry.toContinuousLinearMap)

theorem oneParticleInheritedFockLift_norm (P : Fock.Momentum) (f : OneParticleInheritedSpace P) :
    ‖oneParticleInheritedFockLift P f‖ = ‖f‖ := by
  change ‖(Froehlich.Fiber.energyCoordinates P).symm (Fock.oneParticleInclusion (MathPhys.WeightedL2.coordinates f))‖ = _
  rw [LinearIsometryEquiv.norm_map, Fock.oneParticleInclusion_norm, LinearIsometryEquiv.norm_map]

theorem oneParticleInheritedFockLift_intertwines (P : Fock.Momentum) (f : OneParticleInheritedSpace P) :
    embedding P (oneParticleInheritedFockLift P f) =
      Fock.oneParticleInclusion (oneParticleInheritedEmbedding P f) := by
  apply lp.ext
  funext n
  rw [embedding_apply]
  change sectorEmbedding P n (Fock.oneParticleInclusion (MathPhys.WeightedL2.coordinates f) n) = _
  rw [Fock.oneParticleInclusion_apply, Fock.oneParticleInclusion_apply]
  by_cases h : n = 1
  · subst n
    rw [lp.single_apply_self, lp.single_apply_self]
    exact sectorEmbedding_oneParticle P f
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

/-- The inherited energy coordinate of the one-particle projection. -/
def oneParticleInheritedExtraction (P : Fock.Momentum) : EnergySpace P →L[ℂ] OneParticleInheritedSpace P :=
  MathPhys.WeightedL2.coordinates.symm.toLinearIsometry.toContinuousLinearMap.comp
    (Fock.oneParticleExtraction.comp (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem oneParticleInheritedExtraction_norm_le (P : Fock.Momentum) (x : EnergySpace P) :
    ‖oneParticleInheritedExtraction P x‖ ≤ ‖x‖ := by
  change ‖MathPhys.WeightedL2.coordinates.symm
    (Fock.oneParticleCoordinate.symm (Froehlich.Fiber.energyCoordinates P x 1))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (Froehlich.Fiber.energyCoordinates P x) 1).trans_eq
    ((Froehlich.Fiber.energyCoordinates P).norm_map x)

def oneParticleProjection (P : Fock.Momentum) : EnergySpace P →L[ℂ] OneParticleSpace P :=
  (inheritedToIsolated P).comp (oneParticleInheritedExtraction P)

theorem oneParticleProjection_norm_le (P : Fock.Momentum) (x : EnergySpace P) :
    ‖oneParticleProjection P x‖ ≤ ‖x‖ := by
  change ‖inheritedToIsolated P (oneParticleInheritedExtraction P x)‖ ≤ _
  calc
    _ ≤ ‖inheritedToIsolated P‖ * ‖oneParticleInheritedExtraction P x‖ := (inheritedToIsolated P).le_opNorm _
    _ ≤ 1 * ‖oneParticleInheritedExtraction P x‖ :=
      mul_le_mul_of_nonneg_right (inheritedToIsolated_norm P) (norm_nonneg _)
    _ ≤ ‖x‖ := by simpa only [one_mul] using oneParticleInheritedExtraction_norm_le P x

theorem oneParticleProjection_intertwines (P : Fock.Momentum) (x : EnergySpace P) :
    oneParticleEmbedding P (oneParticleProjection P x) =
      Fock.oneParticleExtraction (embedding P x) := by
  change oneParticleEmbedding P (inheritedToIsolated P (oneParticleInheritedExtraction P x)) = _
  rw [inheritedToIsolated_intertwines]
  apply Fock.oneParticleCoordinate.injective
  rw [Fock.oneParticleExtraction_apply, LinearIsometryEquiv.apply_symm_apply,
    ← sectorEmbedding_oneParticle]
  change sectorEmbedding P 1
    (Fock.oneParticleCoordinate (Fock.oneParticleCoordinate.symm (Froehlich.Fiber.energyCoordinates P x 1))) = embedding P x 1
  rw [LinearIsometryEquiv.apply_symm_apply, embedding_apply]

end WeakCoupling.Energy
