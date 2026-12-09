module

public import MathPhys.QFT.Fock.FiniteParticle
public import WeakCoupling.Fock.Kernel.Operators

/-!
# Vacuum, one-particle, and sector projections

The vacuum and one-particle spaces are embedded into Fock space with explicit extraction
maps and pairing identities. Orthogonal projections onto individual, low, and high
particle sectors are constructed with their norm and adjoint properties.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace WeakCoupling.Fock

/-- The isometry between the one-particle momentum space and the one-particle Fock sector. -/
def oneParticleCoordinate : Fock.OneParticleSpace ≃ₗᵢ[ℂ] Fock.Sector 1 :=
  (kernelOneBoson (E := ℂ)).trans (ordinarySectorKernel 1).symm

theorem oneParticleCoordinate_representative (f : Fock.OneParticleSpace) :
    sectorInclusion 0 (oneParticleCoordinate f) =
      Lp.compMeasurePreserving (fun k : Fock.Configuration 1 => k 0)
        oneBosonCoordinate_preserving f := by
  have h : ordinarySectorKernel 1 (oneParticleCoordinate f) =
      kernelOneBoson f :=
    (ordinarySectorKernel 1).apply_symm_apply _
  have hc := congrArg (fun v : kernelFixed (E := ℂ) 1 =>
    (v : KernelSector ℂ 1)) h
  change sectorInclusion 0 (oneParticleCoordinate f) =
    (kernelOneBoson f : KernelSector ℂ 1) at hc
  rw [kernelOneBoson_coe, kernelSplit_vacuum_one] at hc
  exact hc

/-- Scalar vacuum inclusion into the Fock Hilbert sum. -/
def vacuumInclusion : ℂ →L[ℂ] Fock.Space :=
  lp.singleContinuousLinearMap ℂ Fock.Sector 2 0

/-- The one-particle inclusion into the Fock Hilbert sum. -/
def oneParticleInclusion : Fock.OneParticleSpace →L[ℂ] Fock.Space :=
  (lp.singleContinuousLinearMap ℂ Fock.Sector 2 1).comp
    oneParticleCoordinate.toLinearIsometry.toContinuousLinearMap

/-- The physical one-particle coordinate extracted from the Fock Hilbert sum. -/
def oneParticleExtraction : Fock.Space →L[ℂ] Fock.OneParticleSpace :=
  oneParticleCoordinate.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.evalCLM ℂ Fock.Sector 2 1)

theorem vacuumInclusion_one : vacuumInclusion 1 = Fock.vacuum := rfl

theorem vacuumInclusion_norm (z : ℂ) : ‖vacuumInclusion z‖ = ‖z‖ :=
  lp.norm_single (E := Fock.Sector) (by norm_num : (0 : ℝ≥0∞) < 2) 0 z

theorem oneParticleInclusion_apply (f : Fock.OneParticleSpace) :
    oneParticleInclusion f = lp.single 2 1 (oneParticleCoordinate f) := rfl

theorem oneParticleExtraction_apply (u : Fock.Space) :
    oneParticleExtraction u = oneParticleCoordinate.symm (u 1) := rfl

theorem oneParticleInclusion_norm (f : Fock.OneParticleSpace) :
    ‖oneParticleInclusion f‖ = ‖f‖ := by
  rw [oneParticleInclusion_apply,
    lp.norm_single (E := Fock.Sector) (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact oneParticleCoordinate.norm_map f

theorem oneParticleExtraction_inclusion (f : Fock.OneParticleSpace) :
    oneParticleExtraction (oneParticleInclusion f) = f := by
  change oneParticleCoordinate.symm ((lp.single 2 1 (oneParticleCoordinate f)) 1) = f
  rw [lp.single_apply_self, LinearIsometryEquiv.symm_apply_apply]

theorem oneParticleInclusion_pairing (f : Fock.OneParticleSpace) (u : Fock.Space) :
    ⟪oneParticleInclusion f, u⟫_ℂ = ⟪f, oneParticleExtraction u⟫_ℂ := by
  rw [oneParticleInclusion_apply, lp.inner_single_left]
  exact oneParticleCoordinate.inner_map_eq_flip f (u 1)

theorem oneParticleInclusion_adjoint :
    oneParticleInclusion.adjoint = oneParticleExtraction := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u f
  simpa only [inner_conj_symm] using
    congrArg (starRingEnd ℂ) (oneParticleInclusion_pairing f u).symm

theorem vacuumInclusion_pairing (z : ℂ) (u : Fock.Space) :
    ⟪vacuumInclusion z, u⟫_ℂ = ⟪z, u 0⟫_ℂ :=
  lp.inner_single_left 0 z u

theorem sectorProjection_norm_le (n : ℕ) (u : Fock.Space) :
    ‖_root_.Fock.sectorProjection n u‖ ≤ ‖u‖ := by
  rw [_root_.Fock.sectorProjection_apply,
    lp.norm_single (E := Fock.Sector) (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u n

theorem sectorProjection_opNorm_le (n : ℕ) : ‖_root_.Fock.sectorProjection n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using sectorProjection_norm_le n u

theorem sectorProjection_idempotent (n : ℕ) :
    (_root_.Fock.sectorProjection n).comp (_root_.Fock.sectorProjection n) = _root_.Fock.sectorProjection n := by
  ext u k
  change (lp.single 2 n ((lp.single 2 n (u n)) n)) k = (lp.single 2 n (u n)) k
  rw [lp.single_apply_self]

theorem sectorProjection_pairing (n : ℕ) (u v : Fock.Space) :
    ⟪_root_.Fock.sectorProjection n u, v⟫_ℂ = ⟪u, _root_.Fock.sectorProjection n v⟫_ℂ := by
  rw [_root_.Fock.sectorProjection_apply, _root_.Fock.sectorProjection_apply, lp.inner_single_left,
    lp.inner_single_right]

theorem sectorProjection_adjoint (n : ℕ) :
    (_root_.Fock.sectorProjection n).adjoint = _root_.Fock.sectorProjection n := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (sectorProjection_pairing n)

theorem oneParticleInclusion_extraction (u : Fock.Space) :
    oneParticleInclusion (oneParticleExtraction u) = _root_.Fock.sectorProjection 1 u := by
  change lp.single 2 1 (oneParticleCoordinate (oneParticleCoordinate.symm (u 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Complementary particle projection, including the special case `m = 0`. -/
def highSectorProjection : ℕ → (Fock.Space →L[ℂ] Fock.Space)
  | 0 => ContinuousLinearMap.id ℂ Fock.Space
  | m + 1 => ContinuousLinearMap.id ℂ Fock.Space - Fock.cutoff m

theorem highSectorProjection_apply (m : ℕ) (u : Fock.Space) (n : ℕ) :
    highSectorProjection m u n = if m ≤ n then u n else 0 := by
  cases m with
  | zero => simp [highSectorProjection]
  | succ m =>
    change u n - lp.truncation Fock.Sector m u n = _
    rw [lp.truncation_apply]
    by_cases hn : n ≤ m
    · simp [hn, show ¬m + 1 ≤ n by omega]
    · simp [hn, show m + 1 ≤ n by omega]

theorem highSectorProjection_norm_le (m : ℕ) (u : Fock.Space) :
    ‖highSectorProjection m u‖ ≤ ‖u‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [highSectorProjection_apply]
  split_ifs <;> simp only [le_refl, norm_zero, norm_nonneg]

theorem highSectorProjection_opNorm_le (m : ℕ) : ‖highSectorProjection m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using highSectorProjection_norm_le m u

theorem highSectorProjection_idempotent (m : ℕ) :
    (highSectorProjection m).comp (highSectorProjection m) = highSectorProjection m := by
  ext u n
  change highSectorProjection m (highSectorProjection m u) n = highSectorProjection m u n
  by_cases hn : m ≤ n <;> simp [highSectorProjection_apply, hn]

theorem highSectorProjection_pairing (m : ℕ) (u v : Fock.Space) :
    ⟪highSectorProjection m u, v⟫_ℂ = ⟪u, highSectorProjection m v⟫_ℂ := by
  cases m with
  | zero => rfl
  | succ m =>
    change ⟪u - Fock.cutoff m u, v⟫_ℂ = ⟪u, v - Fock.cutoff m v⟫_ℂ
    rw [inner_sub_left, inner_sub_right, cutoff_pairing]

theorem highSectorProjection_adjoint (m : ℕ) :
    (highSectorProjection m).adjoint = highSectorProjection m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (highSectorProjection_pairing m)

end WeakCoupling.Fock
