module

public import WeakCoupling.Energy.Basic
public import WeakCoupling.Fock.Tensor.Amplification
public import WeakCoupling.Fock.Sectors
public import WeakCoupling.Analysis.Forms.Riesz

/-!
# Changing the total momentum in the energy space

Ratios of the free energy weights give bounded coordinate changes between fibers with
different total momenta. These maps preserve the physical Fock vector and identify the
form domains; sector projections and the one-particle energy space are also constructed.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Energy

def momentumChangeConstant (P Q : Fock.Momentum) : ℝ := Real.sqrt (2 * (1 + ‖P - Q‖ ^ 2))

theorem weight_change_sq (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    Froehlich.Fiber.energyWeight P n k ^ 2 ≤ 2 * (1 + ‖P - Q‖ ^ 2) * Froehlich.Fiber.energyWeight Q n k ^ 2 := by
  have ht : ‖Fock.sectorMomentum n k - P‖ ≤ ‖Fock.sectorMomentum n k - Q‖ + ‖P - Q‖ := by
    have h := norm_sub_le (Fock.sectorMomentum n k - Q) (P - Q)
    have he : Fock.sectorMomentum n k - Q - (P - Q) = Fock.sectorMomentum n k - P := by module
    rwa [he] at h
  have hs : ‖Fock.sectorMomentum n k - P‖ ^ 2 ≤
      2 * ‖Fock.sectorMomentum n k - Q‖ ^ 2 + 2 * ‖P - Q‖ ^ 2 := by
    nlinarith [norm_nonneg (Fock.sectorMomentum n k - P), norm_nonneg (Fock.sectorMomentum n k - Q),
      norm_nonneg (P - Q), sq_nonneg (‖Fock.sectorMomentum n k - Q‖ - ‖P - Q‖)]
  rw [Froehlich.Fiber.energyWeight_sq, Froehlich.Fiber.energyWeight_sq]
  unfold Froehlich.Fiber.freeSymbol
  nlinarith [Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg (sq_nonneg ‖P - Q‖) (Froehlich.Fiber.freeSymbol_nonneg Q n k)]

def weightRatio (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Froehlich.Fiber.energyWeight P n k / Froehlich.Fiber.energyWeight Q n k

theorem weightRatio_measurable (P Q : Fock.Momentum) (n : ℕ) :
    Measurable (weightRatio P Q n) :=
  (Froehlich.Fiber.energyWeight_measurable P n).div (Froehlich.Fiber.energyWeight_measurable Q n)

theorem weightRatio_nonneg (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    0 ≤ weightRatio P Q n k :=
  div_nonneg (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight P n k))
    (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight Q n k))

theorem weightRatio_bound (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    weightRatio P Q n k ≤ momentumChangeConstant P Q := by
  have hw : 0 < Froehlich.Fiber.energyWeight Q n k := zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight Q n k)
  have hc : 0 ≤ momentumChangeConstant P Q := Real.sqrt_nonneg _
  have hcs : momentumChangeConstant P Q ^ 2 = 2 * (1 + ‖P - Q‖ ^ 2) :=
    Real.sq_sqrt (by positivity)
  unfold weightRatio
  apply (div_le_iff₀ hw).mpr
  apply (sq_le_sq₀ (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight P n k)) (mul_nonneg hc hw.le)).mp
  rw [mul_pow, hcs]
  exact weight_change_sq P Q n k

theorem weightRatio_permutation (P Q : Fock.Momentum) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    weightRatio P Q n (fun i => k (τ i)) = weightRatio P Q n k := by
  simp only [weightRatio, Froehlich.Fiber.energyWeight_permutation]

/-- Isolated one-particle graph weight; the inherited full Fock weight has an
additional one. These spaces must not share Riesz representatives by fiat. -/
def oneParticleWeight (P k : Fock.Momentum) : ℝ := Real.sqrt (1 + ‖k - P‖ ^ 2)

theorem oneParticleWeight_measurable (P : Fock.Momentum) :
    Measurable (oneParticleWeight P) := by unfold oneParticleWeight; fun_prop

theorem oneParticleWeight_ge_one (P k : Fock.Momentum) : 1 ≤ oneParticleWeight P k := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg ‖k - P‖]

abbrev OneParticleSpace (P : Fock.Momentum) :=
  MathPhys.WeightedL2 ℂ (oneParticleWeight P) (volume : Measure Fock.Momentum)

def oneParticleEmbedding (P : Fock.Momentum) : OneParticleSpace P →L[ℂ] Fock.OneParticleSpace :=
  MathPhys.WeightedL2.embedding (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P)

theorem oneParticleEmbedding_injective (P : Fock.Momentum) :
    Function.Injective (oneParticleEmbedding P) :=
  MathPhys.WeightedL2.embedding_injective (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P)

theorem oneParticleEmbedding_norm_le (P : Fock.Momentum) (f : OneParticleSpace P) :
    ‖oneParticleEmbedding P f‖ ≤ ‖f‖ :=
  MathPhys.WeightedL2.embedding_norm_le (oneParticleWeight_measurable P) (oneParticleWeight_ge_one P) f
/-- Restrict the bounded multiplier to the symmetric sector. -/
def boundedSymmetricMultiplier (n : ℕ) (m : Fock.Configuration n → ℂ)
    (hm : Measurable m) {C : ℝ} (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    Fock.symmetricSector n →L[ℂ] Fock.symmetricSector n := by
  let L := (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hb)).comp
    (Fock.symmetricInclusion n).toContinuousLinearMap
  apply L.codRestrict (Fock.symmetricSector n).toSubmodule
  intro u
  apply (Fock.symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (Fock.symmetricSector_mem_iff n _).mp u.property τ
  have he := MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hb)
    ((Fock.symmetricInclusion n) u)
  filter_upwards [he, (Fock.permute_preserving n τ).quasiMeasurePreserving.ae he, hs]
    with k hout hin hs
  simp only [Fock.permute_eq] at hin
  change L u (fun i => k (τ i)) = L u k
  simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  rw [← hin, ← hout, hp τ k]
  change (m k) • (u : Fock.AmbientSector n) (fun i => k (τ i)) =
    (m k) • (u : Fock.AmbientSector n) k
  rw [hs]

theorem boundedSymmetricMultiplier_norm (n : ℕ) (m : Fock.Configuration n → ℂ)
    (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    ‖boundedSymmetricMultiplier n m hm hb hp‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hb)
    ((Fock.symmetricInclusion n) u)‖ ≤ C * ‖u‖
  have h := (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hb)).le_opNorm
    ((Fock.symmetricInclusion n) u)
  exact h.trans (by
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right
      (MathPhys.L2.boundedMultiplier_opNorm_le m hm hC (Eventually.of_forall hb)) (norm_nonneg _))

theorem weightRatio_complex_bound (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    ‖(weightRatio P Q n k : ℂ)‖ ≤ momentumChangeConstant P Q := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weightRatio_nonneg P Q n k)]
  exact weightRatio_bound P Q n k

def sectorEnergyChange (P Q : Fock.Momentum) : ∀ n, Fock.Sector n →L[ℂ] Fock.Sector n
  | 0 => (weightRatio P Q 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => boundedSymmetricMultiplier (n+1) (fun k => (weightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (weightRatio_measurable P Q (n+1)))
      (weightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (weightRatio_permutation P Q (n+1) τ k))

theorem sectorEnergyChange_norm (P Q : Fock.Momentum) (n : ℕ) :
    ‖sectorEnergyChange P Q n‖ ≤ momentumChangeConstant P Q := by
  cases n with
  | zero =>
    change ‖(weightRatio P Q 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ _
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact weightRatio_complex_bound P Q 0 0
  | succ n =>
    exact boundedSymmetricMultiplier_norm (n+1) (fun k => (weightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (weightRatio_measurable P Q (n+1)))
      (Real.sqrt_nonneg _) (weightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (weightRatio_permutation P Q (n+1) τ k))

/-- Coordinates preserving the physical vector: target momentum P, source Q. -/
def coordinateChange (P Q : Fock.Momentum) : EnergySpace Q →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lp.diagonalMap (sectorEnergyChange P Q) (Real.sqrt_nonneg _) (sectorEnergyChange_norm P Q)).comp
      (Froehlich.Fiber.energyCoordinates Q).toLinearIsometry.toContinuousLinearMap)

theorem coordinateChange_norm_le (P Q : Fock.Momentum) :
    ‖coordinateChange P Q‖ ≤ momentumChangeConstant P Q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  change ‖(Froehlich.Fiber.energyCoordinates P).symm (lp.diagonalMap (sectorEnergyChange P Q)
    (Real.sqrt_nonneg _) (sectorEnergyChange_norm P Q) (Froehlich.Fiber.energyCoordinates Q x))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have h := lp.diagonalMap_norm_le (sectorEnergyChange P Q) (Real.sqrt_nonneg _)
    (sectorEnergyChange_norm P Q) (Froehlich.Fiber.energyCoordinates Q x)
  rw [(Froehlich.Fiber.energyCoordinates Q).norm_map x] at h
  exact h

theorem boundedSymmetricMultiplier_ae (n : ℕ) (m : Fock.Configuration n → ℂ)
    (hm : Measurable m) {C : ℝ} (hb : ∀ k, ‖m k‖ ≤ C)
    (hp : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    (u : Fock.symmetricSector n) :
    (fun k => m k • (u : Fock.AmbientSector n) k) =ᵐ[Fock.sectorMeasure n]
      (boundedSymmetricMultiplier n m hm hb hp u : Fock.AmbientSector n) := by
  have h := MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hb)
    ((Fock.symmetricInclusion n) u)
  change (fun k => m k • ((Fock.symmetricInclusion n) u) k) =ᵐ[Fock.sectorMeasure n]
    MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hb) ((Fock.symmetricInclusion n) u)
  exact h

theorem sectorEnergyChange_ae (P Q : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    (fun k => (weightRatio P Q n k : ℂ) • physicalSector n u k) =ᵐ[Fock.sectorMeasure n]
      physicalSector n (sectorEnergyChange P Q n u) := by
  cases n with
  | zero =>
    filter_upwards [Fock.vacuumEmbedding_ae u,
      Fock.vacuumEmbedding_ae (sectorEnergyChange P Q 0 u)] with k hu hv
    change (weightRatio P Q 0 k : ℂ) * Fock.vacuumEmbedding u k =
      Fock.vacuumEmbedding (sectorEnergyChange P Q 0 u) k
    rw [hu, hv, show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact boundedSymmetricMultiplier_ae (n+1) (fun k => (weightRatio P Q (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (weightRatio_measurable P Q (n+1)))
      (weightRatio_complex_bound P Q (n+1))
      (fun τ k => congrArg Complex.ofReal (weightRatio_permutation P Q (n+1) τ k)) u

theorem coordinateChange_apply (P Q : Fock.Momentum) (x : EnergySpace Q) (n : ℕ) :
    Froehlich.Fiber.energyCoordinates P (coordinateChange P Q x) n =
      sectorEnergyChange P Q n (Froehlich.Fiber.energyCoordinates Q x n) := by
  change Froehlich.Fiber.energyCoordinates P ((Froehlich.Fiber.energyCoordinates P).symm
    (lp.diagonalMap (sectorEnergyChange P Q) (Real.sqrt_nonneg _)
      (sectorEnergyChange_norm P Q) (Froehlich.Fiber.energyCoordinates Q x))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem coordinateChange_intertwines (P Q : Fock.Momentum) (x : EnergySpace Q) :
    embedding P (coordinateChange P Q x) = embedding Q x := by
  apply lp.ext
  funext n
  apply (physicalSector n).injective
  apply Lp.ext
  have hp := embedding_weighted_ae P (coordinateChange P Q x) n
  rw [coordinateChange_apply] at hp
  filter_upwards [hp, embedding_weighted_ae Q x n,
    sectorEnergyChange_ae P Q n (Froehlich.Fiber.energyCoordinates Q x n)] with k hp hq hi
  simp only [smul_eq_mul] at hp hq hi
  have hn : Froehlich.Fiber.energyWeight Q n k ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight Q n k))
  have hr : weightRatio P Q n k * Froehlich.Fiber.energyWeight Q n k = Froehlich.Fiber.energyWeight P n k := by
    unfold weightRatio
    exact div_mul_cancel₀ _ hn
  have hw : (Froehlich.Fiber.energyWeight P n k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (Froehlich.Fiber.one_le_energyWeight P n k)))
  apply mul_left_cancel₀ hw
  calc
    (Froehlich.Fiber.energyWeight P n k : ℂ) * physicalSector n (embedding P (coordinateChange P Q x) n) k =
        physicalSector n (sectorEnergyChange P Q n (Froehlich.Fiber.energyCoordinates Q x n)) k := hp
    _ = (weightRatio P Q n k : ℂ) * physicalSector n (Froehlich.Fiber.energyCoordinates Q x n) k := hi.symm
    _ = ((weightRatio P Q n k : ℂ) * (Froehlich.Fiber.energyWeight Q n k : ℂ)) *
        physicalSector n (embedding Q x n) k := by rw [← hq, mul_assoc]
    _ = (Froehlich.Fiber.energyWeight P n k : ℂ) * physicalSector n (embedding Q x n) k := by
      rw [← Complex.ofReal_mul, hr]

theorem coordinateChange_inverse (P Q : Fock.Momentum) :
    (coordinateChange Q P).comp (coordinateChange P Q) = .id ℂ (EnergySpace Q) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (embedding_injective Q)
  change embedding Q (coordinateChange Q P (coordinateChange P Q x)) = embedding Q x
  rw [coordinateChange_intertwines, coordinateChange_intertwines]

theorem embedding_ranges_eq (P Q : Fock.Momentum) :
    Set.range (embedding P) = Set.range (embedding Q) := by
  ext u
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨coordinateChange Q P x, coordinateChange_intertwines Q P x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨coordinateChange P Q x, coordinateChange_intertwines P Q x⟩

theorem coordinateChange_norm_sq (P Q : Fock.Momentum) :
    ‖coordinateChange P Q‖ ^ 2 ≤ 2 * (1 + ‖P - Q‖ ^ 2) := by
  have h := (sq_le_sq₀ (norm_nonneg (coordinateChange P Q))
    (Real.sqrt_nonneg (2 * (1 + ‖P - Q‖ ^ 2)))).mpr (coordinateChange_norm_le P Q)
  exact h.trans_eq (Real.sq_sqrt (by positivity))

/-- Particle selection on weighted coordinates, preserving exactly that selection physically. -/
def sectorProjection (P : Fock.Momentum) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((_root_.Fock.sectorProjection m).comp (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem sectorProjection_apply (P : Fock.Momentum) (m n : ℕ) (x : EnergySpace P) :
    Froehlich.Fiber.energyCoordinates P (sectorProjection P m x) n =
      if n = m then Froehlich.Fiber.energyCoordinates P x n else 0 := by
  change (lp.single 2 m (Froehlich.Fiber.energyCoordinates P x m)) n = _
  by_cases h : n = m
  · subst n
    simp
  · simp [lp.single_apply, h]

theorem sectorProjection_norm_le (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    ‖sectorProjection P m x‖ ≤ ‖x‖ := by
  change ‖_root_.Fock.sectorProjection m (Froehlich.Fiber.energyCoordinates P x)‖ ≤ ‖x‖
  exact (Fock.sectorProjection_norm_le m _).trans_eq ((Froehlich.Fiber.energyCoordinates P).norm_map x)

theorem sectorProjection_intertwines (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    embedding P (sectorProjection P m x) = _root_.Fock.sectorProjection m (embedding P x) := by
  apply lp.ext
  funext n
  rw [embedding_apply, sectorProjection_apply]
  change sectorEmbedding P n (if n = m then Froehlich.Fiber.energyCoordinates P x n else 0) =
    (lp.single 2 m (embedding P x m)) n
  by_cases h : n = m
  · subst n
    simp only [ite_true, lp.single_apply, Pi.single_eq_same, embedding_apply]
  · simp [h, lp.single_apply]

def lowProjection (P : Fock.Momentum) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((_root_.Fock.cutoff m).comp (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem lowProjection_apply (P : Fock.Momentum) (m n : ℕ) (x : EnergySpace P) :
    Froehlich.Fiber.energyCoordinates P (lowProjection P m x) n =
      if n ≤ m then Froehlich.Fiber.energyCoordinates P x n else 0 :=
  lp.truncation_apply Fock.Sector m (Froehlich.Fiber.energyCoordinates P x) n

theorem lowProjection_norm_le (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    ‖lowProjection P m x‖ ≤ ‖x‖ := by
  change ‖_root_.Fock.cutoff m (Froehlich.Fiber.energyCoordinates P x)‖ ≤ ‖x‖
  exact (_root_.Fock.cutoff_norm_le m _).trans_eq ((Froehlich.Fiber.energyCoordinates P).norm_map x)

theorem lowProjection_intertwines (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    embedding P (lowProjection P m x) = _root_.Fock.cutoff m (embedding P x) := by
  apply lp.ext
  funext n
  rw [embedding_apply, lowProjection_apply]
  change sectorEmbedding P n (if n ≤ m then Froehlich.Fiber.energyCoordinates P x n else 0) =
    lp.truncation Fock.Sector m (embedding P x) n
  rw [lp.truncation_apply]
  split_ifs <;> simp only [map_zero, embedding_apply]

def highProjection (P : Fock.Momentum) (m : ℕ) : EnergySpace P →L[ℂ] EnergySpace P :=
  (Froehlich.Fiber.energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Fock.highSectorProjection m).comp (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem highProjection_apply (P : Fock.Momentum) (m n : ℕ) (x : EnergySpace P) :
    Froehlich.Fiber.energyCoordinates P (highProjection P m x) n =
      if m ≤ n then Froehlich.Fiber.energyCoordinates P x n else 0 :=
  Fock.highSectorProjection_apply m (Froehlich.Fiber.energyCoordinates P x) n

theorem highProjection_norm_le (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    ‖highProjection P m x‖ ≤ ‖x‖ := by
  change ‖Fock.highSectorProjection m (Froehlich.Fiber.energyCoordinates P x)‖ ≤ ‖x‖
  exact (Fock.highSectorProjection_norm_le m _).trans_eq ((Froehlich.Fiber.energyCoordinates P).norm_map x)

theorem highProjection_intertwines (P : Fock.Momentum) (m : ℕ) (x : EnergySpace P) :
    embedding P (highProjection P m x) = Fock.highSectorProjection m (embedding P x) := by
  apply lp.ext
  funext n
  rw [embedding_apply, highProjection_apply, Fock.highSectorProjection_apply]
  split_ifs <;> simp only [map_zero, embedding_apply]

theorem sectorEmbedding_weighted_ae (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    (fun k => (Froehlich.Fiber.energyWeight P n k : ℂ) • physicalSector n (sectorEmbedding P n u) k)
      =ᵐ[Fock.sectorMeasure n] physicalSector n u := by
  have h := embedding_weighted_ae P
    ((Froehlich.Fiber.energyCoordinates P).symm (lp.single 2 n u)) n
  simpa only [embedding_apply, LinearIsometryEquiv.apply_symm_apply, lp.single_apply,
    Pi.single_eq_same] using h

theorem sectorProjection_pairing (P : Fock.Momentum) (m : ℕ) (x y : EnergySpace P) :
    ⟪sectorProjection P m x, y⟫_ℂ = ⟪x, sectorProjection P m y⟫_ℂ :=
  Fock.sectorProjection_pairing m (Froehlich.Fiber.energyCoordinates P x) (Froehlich.Fiber.energyCoordinates P y)

theorem lowProjection_pairing (P : Fock.Momentum) (m : ℕ) (x y : EnergySpace P) :
    ⟪lowProjection P m x, y⟫_ℂ = ⟪x, lowProjection P m y⟫_ℂ :=
  _root_.Fock.cutoff_pairing m (Froehlich.Fiber.energyCoordinates P x) (Froehlich.Fiber.energyCoordinates P y)

theorem highProjection_pairing (P : Fock.Momentum) (m : ℕ) (x y : EnergySpace P) :
    ⟪highProjection P m x, y⟫_ℂ = ⟪x, highProjection P m y⟫_ℂ :=
  Fock.highSectorProjection_pairing m (Froehlich.Fiber.energyCoordinates P x) (Froehlich.Fiber.energyCoordinates P y)

theorem sectorProjection_adjoint (P : Fock.Momentum) (m : ℕ) :
    (sectorProjection P m).adjoint = sectorProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (sectorProjection_pairing P m)

theorem lowProjection_adjoint (P : Fock.Momentum) (m : ℕ) :
    (lowProjection P m).adjoint = lowProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (lowProjection_pairing P m)

theorem highProjection_adjoint (P : Fock.Momentum) (m : ℕ) :
    (highProjection P m).adjoint = highProjection P m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (highProjection_pairing P m)

end WeakCoupling.Energy
