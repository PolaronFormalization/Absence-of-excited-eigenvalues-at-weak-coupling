module

public import WeakCoupling.GroundSource.Saturation.WeakCancellation
public import WeakCoupling.GroundSource.Saturation.AnnularInfrared
public import WeakCoupling.GroundSource.Saturation.AnnularSeparation

/-!
# Patching the infrared identity

A countable family of annuli patches the local equalities into an almost-everywhere
identity away from the origin. The singleton at the origin has measure zero.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Classical
namespace WeakCoupling.GroundSource.Saturation

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (CD : ℝ) (hCD : 0 ≤ CD)
    (hquad : ∀ q : Fock.Momentum, |Resolvent.Auxiliary.selfEnergy e q he g hg hs-e| ≤ CD*g^2*‖q‖^2)

def infraredDifference : Fock.OneParticleSpace :=
  ((1+e : ℝ) : ℂ) • Threshold.Operator.sourceVector e he g hg hs 0 (by simp)-
    Threshold.Operator.hilbertOperator e he g hg hs CD hCD hquad 0 (by simp)
      (Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs))

def infraredCoefficient : ℂ :=
  ⟪Threshold.Operator.sourceVector e he g hg hs 0 (by simp),
    Threshold.Form.radialMap (GroundSource.oneEnergy e he g hg hs)⟫_ℂ-
      ((1+e : ℝ) : ℂ)*(Kernel.Regularity.constant e he g hg hs 0 : ℂ)

variable (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant*|g|^2 ≤ e)
    (hquadratic : Interaction.Sectors.sectorQuadraticConstant*|g|^2 ≤ 1/8)
    (hanchor : Resolvent.Auxiliary.selfEnergy e 0 he g hg hs = e)

include hquarter heLower hquadratic hanchor in
theorem infrared_identity_on_annulus (M : ℝ) (hM : 1 ≤ M) :
    ∀ᵐ q ∂volume, q ∈ annulus M →
      infraredDifference e he g hg hs CD hCD hquad q =
        ((g/‖q‖^2 : ℝ) : ℂ)*infraredCoefficient e he g hg hs := by
  let d := infraredDifference e he g hg hs CD hCD hquad
  let a := infraredCoefficient e he g hg hs
  let t := annularInfraredVector g M hM
  have htest (z : Fock.OneParticleSpace) (hz : ∀ᵐ q ∂volume, q ∉ annulus M → z q = 0) :
      ⟪z,d⟫_ℂ = ⟪z,t⟫_ℂ*a := by
    have ht : ⟪z,t⟫_ℂ = ∫ q : Fock.Momentum,(starRingEnd ℂ) (z q)*((g/‖q‖^2 : ℝ) : ℂ) := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [annularInfraredVector_ae g M hM,hz] with q ht hz
      rw [RCLike.inner_apply',ht]
      by_cases hq : q ∈ annulus M
      · rw [annularInfraredRow,Set.indicator_of_mem hq]
      · rw [annularInfraredRow,Set.indicator_of_notMem hq,hz hq]
        simp only [map_zero,zero_mul]
    rw [ht]
    exact annular_weak_cancellation e he g hg hs CD hCD hquad
      hquarter heLower hquadratic hanchor M hM z hz
  have hsep := annular_separation M d t a htest
  filter_upwards [hsep,annularInfraredVector_ae g M hM] with q hsep ht hq
  have h := hsep hq
  rw [ht,annularInfraredRow,Set.indicator_of_mem hq] at h
  exact h.trans (mul_comm _ _)

include hquarter heLower hquadratic hanchor in
/-- Countably many annuli patch the source identity outside the null singleton. -/
theorem infrared_identity :
    ∀ᵐ q ∂volume, infraredDifference e he g hg hs CD hCD hquad q =
      ((g/‖q‖^2 : ℝ) : ℂ)*infraredCoefficient e he g hg hs := by
  have hall : ∀ n : ℕ, ∀ᵐ q ∂volume, q ∈ annulus ((n : ℝ)+1) →
      infraredDifference e he g hg hs CD hCD hquad q =
        ((g/‖q‖^2 : ℝ) : ℂ)*infraredCoefficient e he g hg hs := by
    intro n
    exact infrared_identity_on_annulus e he g hg hs CD hCD hquad
      hquarter heLower hquadratic hanchor ((n : ℝ)+1) (by have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  filter_upwards [ae_all_iff.mpr hall,(volume : Measure Fock.Momentum).ae_ne 0] with q hq hq0
  obtain ⟨n,hn⟩ := exists_nat_ge (max ‖q‖ ‖q‖⁻¹)
  have hnorm : ‖q‖ ≤ (n : ℝ)+1 := (le_max_left _ _).trans (hn.trans (by linarith))
  have hinv : ‖q‖⁻¹ ≤ (n : ℝ)+1 := (le_max_right _ _).trans (hn.trans (by linarith))
  have hMp : 0 < (n : ℝ)+1 := by positivity
  have hpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  exact hq n ⟨(inv_le_comm₀ hMp hpos).mpr hinv,hnorm⟩

end WeakCoupling.GroundSource.Saturation
