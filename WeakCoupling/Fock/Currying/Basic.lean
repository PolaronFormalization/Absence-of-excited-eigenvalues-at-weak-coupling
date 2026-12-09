module

public import WeakCoupling.Fock.Sectors
public import WeakCoupling.Fock.Tensor.Amplification
public import WeakCoupling.Fock.Currying.Sections

/-!
# Separating one momentum from a symmetric sector

Separating one momentum coordinate defines an isometric map from a symmetric sector to a
Bochner space of smaller symmetric sectors. The construction proves symmetry of the
sections and the almost-everywhere representative formula needed for annihilation
fields.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace WeakCoupling.Fock.Currying

/-- Split off the first momentum coordinate and apply the inverse Fubini unitary. -/
def ambientCurry (n : ℕ) : Fock.AmbientSector (n+1) ≃ₗᵢ[ℂ]
    Lp (Fock.AmbientSector n) 2 (volume : Measure Fock.Momentum) :=
  (Fock.splitUnitary n 0).trans
    (Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).symm

/-- The unprojected curried field is already an isometry on the input sector. -/
def sectorToAmbient (n : ℕ) : Fock.Sector (n+1) →ₗᵢ[ℂ]
    Lp (Fock.AmbientSector n) 2 (volume : Measure Fock.Momentum) :=
  (ambientCurry n).toLinearIsometry.comp (Fock.sectorInclusion n)

theorem ambientCurry_product (n : ℕ) (u : Fock.AmbientSector (n+1)) :
    Analysis.L2.productUnitary volume (Fock.sectorMeasure n) (ambientCurry n u) =
      Fock.splitUnitary n 0 u :=
  (Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).apply_symm_apply _

/-- An instantiated application confirming the inverse-product direction on rectangles. -/
theorem inverseProduct_rectangle (n : ℕ) (A : Set Fock.Momentum)
    (B : Set (Fock.Configuration n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAf : (volume : Measure Fock.Momentum) A ≠ ∞) (hBf : Fock.sectorMeasure n B ≠ ∞)
    (z : ℂ) :
    (Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).symm
      (indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) z) =
      indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf z) := by
  apply (Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Analysis.L2.productUnitary_rectangle volume (Fock.sectorMeasure n)
    A B hA hB hAf hBf z).symm

/-- The pointwise projection followed by the prescribed inverse sector identification.
At `n = 0` the latter is the scalar-vacuum inverse. -/
def symmetricProjection (n : ℕ) : Fock.AmbientSector n →L[ℂ] Fock.Sector n :=
  (Fock.ordinarySectorKernel n).symm.toLinearIsometry.toContinuousLinearMap.comp
    (Fock.kernelFixedProjection (E := ℂ) n)

theorem symmetricProjection_norm_le (n : ℕ) (u : Fock.AmbientSector n) :
    ‖symmetricProjection n u‖ ≤ ‖u‖ := by
  change ‖(Fock.ordinarySectorKernel n).symm (Fock.kernelFixedProjection n u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact Fock.kernelSymmetrizer_norm_le n u

theorem symmetricProjection_opNorm (n : ℕ) : ‖symmetricProjection n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using symmetricProjection_norm_le n u

theorem symmetricProjection_inclusion (n : ℕ) (u : Fock.Sector n) :
    symmetricProjection n
      (Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n u)) = u := by
  change (Fock.ordinarySectorKernel n).symm
    (Fock.kernelFixedProjection n
      (Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n u))) = u
  have he : Fock.kernelFixedProjection n
      (Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n u)) =
      Fock.ordinarySectorKernel n u := by
    apply Subtype.ext
    exact Fock.kernelSymmetrizer_of_fixed n _ (Fock.ordinarySectorKernel n u).property
  rw [he, LinearIsometryEquiv.symm_apply_apply]

/-- Currying on the canonical symmetric sectors. -/
def curry (n : ℕ) : Fock.Sector (n+1) →L[ℂ]
    Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) :=
  (Analysis.L2.amplify volume (symmetricProjection n)).comp
    (sectorToAmbient n).toContinuousLinearMap

theorem curry_ae (n : ℕ) (u : Fock.Sector (n+1)) :
    curry n u =ᵐ[volume]
      (fun k => symmetricProjection n (sectorToAmbient n u k)) :=
  Analysis.L2.amplify_ae volume (symmetricProjection n) (sectorToAmbient n u)

theorem curry_norm_le (n : ℕ) (u : Fock.Sector (n+1)) :
    ‖curry n u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖Analysis.L2.amplify volume (symmetricProjection n)‖ * ‖sectorToAmbient n u‖ :=
      (Analysis.L2.amplify volume (symmetricProjection n)).le_opNorm _
    _ ≤ 1 * ‖sectorToAmbient n u‖ :=
      mul_le_mul_of_nonneg_right
        ((Analysis.L2.amplify_norm_le volume (symmetricProjection n)).trans
          (symmetricProjection_opNorm n)) (norm_nonneg _)
    _ = ‖u‖ := by rw [one_mul, LinearIsometry.norm_map]

/-- The distinguished coordinate is fixed while the remaining coordinates are permuted. -/
theorem splitCoordinates_spectator (n : ℕ) (τ : Equiv.Perm (Fin n))
    (p : Fock.Momentum × Fock.Configuration n) :
    Fock.permute (n+1) (Fock.extendSpectator n τ)
      ((Fock.splitCoordinates n 0).symm p) =
      (Fock.splitCoordinates n 0).symm
        (p.1, Fock.permute n τ p.2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz := (Fock.extendSpectator n τ).property
    change (Fock.extendSpectator n τ : Equiv.Perm (Fin (n+1))) 0 = 0 at hz
    simp only [Fock.permute_apply, hz]
    exact (Fock.insertCoordinate_same n 0 p.1 p.2).trans
      (Fock.insertCoordinate_same n 0 p.1
        (Fock.permute n τ p.2)).symm
  · simp only [Fock.permute_apply, Fock.extendSpectator_succ]
    calc
      _ = p.2 (τ j) := by
        simpa only [Fin.zero_succAbove] using Fock.insertCoordinate_succAbove n 0 p.1 p.2 (τ j)
      _ = Fock.permute n τ p.2 j :=
        (Fock.permute_apply n τ p.2 j).symm
      _ = _ := by
        simpa only [Fin.zero_succAbove] using
          (Fock.insertCoordinate_succAbove n 0 p.1
            (Fock.permute n τ p.2) j).symm

theorem splitSector_spectator_fixed (n : ℕ) (u : Fock.Sector (n+1))
    (τ : Equiv.Perm (Fin n)) :
    Fock.productPermutation volume n τ
      (Fock.splitUnitary n 0 (Fock.sectorInclusion n u)) =
      Fock.splitUnitary n 0 (Fock.sectorInclusion n u) := by
  let v := Fock.splitUnitary n 0 (Fock.sectorInclusion n u)
  let ρ : Fock.Momentum × Fock.Configuration n → Fock.Momentum × Fock.Configuration n :=
    fun p => (p.1, Fock.permute n τ p.2)
  have hρ : MeasurePreserving ρ
      ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n))
      ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
    (MeasurePreserving.id volume).prod (Fock.permute_preserving n τ)
  have hs := Fock.splitUnitary_ae n 0 (Fock.sectorInclusion n u)
  have hu := (Fock.permutation_fixed_iff (n+1)
    (Fock.extendSpectator n τ) (Fock.sectorInclusion n u)).mp
      (u.property (Fock.extendSpectator n τ))
  apply Lp.ext
  filter_upwards [Fock.productPermutation_ae volume n τ v, hs,
    hρ.quasiMeasurePreserving.ae hs,
    (Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hu]
    with p hp hs₀ hs₁ hu₀
  change _ = v p
  rw [hp]
  have hr : v (ρ p) = v p := by
    rw [hs₁]
    change Fock.sectorInclusion n u ((Fock.splitCoordinates n 0).symm
      (p.1, Fock.permute n τ p.2)) = v p
    rw [← splitCoordinates_spectator n τ p]
    exact hu₀.trans hs₀.symm
  simpa only [ρ, Fock.permute_eq] using hr

/-- The unprojected slices lie in the closed symmetric subspace a.e. -/
theorem sectorToAmbient_symmetric_ae (n : ℕ) (u : Fock.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), sectorToAmbient n u k ∈ Fock.symmetricSector n := by
  obtain ⟨w, hw⟩ := (Fock.symmetricProduct_range volume n
    (Fock.splitUnitary n 0 (Fock.sectorInclusion n u))).mpr
      (splitSector_spectator_fixed n u)
  have hr : Analysis.L2.amplify volume (Fock.symmetricInclusion n).toContinuousLinearMap w =
      sectorToAmbient n u := by
    apply (Analysis.L2.productUnitary (E := ℂ) volume (Fock.sectorMeasure n)).injective
    exact hw.trans (ambientCurry_product n (Fock.sectorInclusion n u)).symm
  rw [← hr]
  filter_upwards [Analysis.L2.amplify_ae volume
    (Fock.symmetricInclusion n).toContinuousLinearMap w] with k hk
  rw [hk]
  exact (w k).property

theorem curry_norm (n : ℕ) (u : Fock.Sector (n+1)) :
    ‖curry n u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (sectorToAmbient n).norm_map u]
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [curry_ae n u, sectorToAmbient_symmetric_ae n u] with k hk hs
  rw [hk]
  change ‖(Fock.ordinarySectorKernel n).symm
    (Fock.kernelFixedProjection n (sectorToAmbient n u k))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖Fock.kernelSymmetrizer n (sectorToAmbient n u k)‖ ^ 2 = _
  rw [Fock.kernelSymmetrizer_of_fixed n _ ((Fock.scalarSmearingKernelFixed_iff n _).mpr hs)]

def isometry (n : ℕ) : Fock.Sector (n+1) →ₗᵢ[ℂ]
    Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) where
  toLinearMap := (curry n).toLinearMap
  norm_map' := curry_norm n

theorem kernelRepresentative_zero (z : ℂ) :
    Fock.kernelFixedInclusion 0 (Fock.ordinarySectorKernel 0 z) =
      Fock.vacuumAdapter z := rfl

theorem kernelRepresentative_succ (n : ℕ) (u : Fock.Sector (n+1)) :
    Fock.kernelFixedInclusion (n+1) (Fock.ordinarySectorKernel (n+1) u) =
      Fock.sectorInclusion n u := rfl

theorem kernelRepresentative_sliceProjection (n : ℕ) (v : Fock.AmbientSector n)
    (hv : v ∈ Fock.kernelFixed (E := ℂ) n) :
    Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n (symmetricProjection n v)) = v := by
  change Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n
    ((Fock.ordinarySectorKernel n).symm (Fock.kernelFixedProjection n v))) = v
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Fock.kernelSymmetrizer_of_fixed n v hv

theorem curry_kernelRepresentative_ae (n : ℕ) (u : Fock.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n (curry n u k)) =
        sectorToAmbient n u k := by
  filter_upwards [curry_ae n u, sectorToAmbient_symmetric_ae n u] with k hk hs
  rw [hk]
  exact kernelRepresentative_sliceProjection n _ ((Fock.scalarSmearingKernelFixed_iff n _).mpr hs)

/-- Canonical representative sections of the exact source composition, with one a.e.
quantifier for the external momentum and one for the remaining coordinates. -/
theorem curry_sections (n : ℕ) (u : Fock.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.kernelFixedInclusion n
        (Fock.ordinarySectorKernel n (curry n u k)) : Fock.AmbientSector n) =ᵐ[Fock.sectorMeasure n]
          (fun K => Fock.sectorInclusion n u ((Fock.splitCoordinates n 0).symm (k,K))) := by
  have hp := productUnitary_sections volume (Fock.sectorMeasure n) (sectorToAmbient n u)
  have he : Analysis.L2.productUnitary volume (Fock.sectorMeasure n) (sectorToAmbient n u) =
      Fock.splitUnitary n 0 (Fock.sectorInclusion n u) :=
    ambientCurry_product n (Fock.sectorInclusion n u)
  rw [he] at hp
  have hs := Measure.ae_ae_of_ae_prod (Fock.splitUnitary_ae n 0 (Fock.sectorInclusion n u))
  filter_upwards [hp, hs, curry_kernelRepresentative_ae n u] with k hk hs₀ hr
  rw [hr]
  exact hk.symm.trans hs₀

/-- The section and membership statement for arbitrary source and target representatives.
No value of either L² class at a prescribed momentum is used. -/
theorem curry_arbitrary_representatives (n : ℕ) (u : Fock.Sector (n+1))
    (r : Fock.Configuration (n+1) → ℂ)
    (hr : (Fock.sectorInclusion n u : Fock.Configuration (n+1) → ℂ) =ᵐ[Fock.sectorMeasure (n+1)] r)
    (s : Fock.Momentum → Fock.Sector n)
    (hs : (curry n u : Fock.Momentum → Fock.Sector n) =ᵐ[volume] s) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      MemLp (fun K => r ((Fock.splitCoordinates n 0).symm (k,K))) 2 (Fock.sectorMeasure n) ∧
        (Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n (s k)) : Fock.AmbientSector n) =ᵐ[Fock.sectorMeasure n]
          (fun K => r ((Fock.splitCoordinates n 0).symm (k,K))) := by
  have hi := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hr)
  filter_upwards [curry_sections n u, hi, hs] with k hk hi₀ hs₀
  have h : (Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n (s k)) : Fock.AmbientSector n) =ᵐ[Fock.sectorMeasure n]
      (fun K => r ((Fock.splitCoordinates n 0).symm (k,K))) := by
    rw [← hs₀]
    exact hk.trans hi₀
  exact ⟨(Lp.memLp _).ae_eq h, h⟩

end WeakCoupling.Fock.Currying
