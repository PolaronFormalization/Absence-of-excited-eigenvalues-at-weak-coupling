module

public import WeakCoupling.Energy.Transport
public import WeakCoupling.Fock.NumberSpace

/-!
# From fiber energy to number energy

The free fiber energy controls the number form norm. A bounded map from the fiber energy
space to the number form space intertwines their embeddings into Fock space.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Energy

def sectorNumberMap (P : Fock.Momentum) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  (Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEmbedding P n

theorem sectorNumberMap_bound (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    ‖sectorNumberMap P n u‖ ≤ ‖u‖ := by
  rw [← (physicalSector n).norm_map (sectorNumberMap P n u),
    ← (physicalSector n).norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  have hsm := Lp.coeFn_smul (Real.sqrt ((n : ℝ)+1) : ℂ)
    (physicalSector n (sectorEmbedding P n u))
  filter_upwards [sectorEmbedding_weighted_ae P n u, hsm] with k hk hsm
  change ‖physicalSector n ((Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEmbedding P n u) k‖ ≤ _
  rw [map_smul, hsm, Pi.smul_apply, ← hk, norm_smul, norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (zero_le_one.trans (Froehlich.Fiber.one_le_energyWeight P n k))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold Froehlich.Fiber.energyWeight Froehlich.Fiber.freeSymbol
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ‖Fock.sectorMomentum n k - P‖]

theorem sectorNumberMap_norm (P : Fock.Momentum) (n : ℕ) : ‖sectorNumberMap P n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using sectorNumberMap_bound P n u

/-- This map preserves the physical vector and changes its Hilbert graph norm. -/
def numberCoordinates (P : Fock.Momentum) : EnergySpace P →L[ℂ] Fock.NumberFormSpace :=
  (lp.diagonalMap (sectorNumberMap P) zero_le_one (sectorNumberMap_norm P)).comp
    (Froehlich.Fiber.energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem numberCoordinates_norm_le (P : Fock.Momentum) (x : EnergySpace P) :
    ‖numberCoordinates P x‖ ≤ ‖x‖ := by
  have h := lp.diagonalMap_norm_le (sectorNumberMap P) zero_le_one
    (sectorNumberMap_norm P) (Froehlich.Fiber.energyCoordinates P x)
  rw [one_mul, (Froehlich.Fiber.energyCoordinates P).norm_map x] at h
  exact h

theorem numberCoordinates_intertwines (P : Fock.Momentum) (x : EnergySpace P) :
    Fock.numberFormEmbedding (numberCoordinates P x) = embedding P x := by
  apply lp.ext
  funext n
  rw [Fock.numberFormEmbedding_sqrt_apply, embedding_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) •
    ((Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEmbedding P n (Froehlich.Fiber.energyCoordinates P x n)) = _
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by positivity)))]
  simp only [Complex.ofReal_one, one_smul]

end WeakCoupling.Energy
