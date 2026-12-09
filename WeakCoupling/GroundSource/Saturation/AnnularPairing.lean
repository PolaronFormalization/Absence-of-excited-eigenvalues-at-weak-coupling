module

public import WeakCoupling.GroundSource.Saturation.AnnularTest
public import WeakCoupling.Threshold.Form.SourcePairings

/-!
# Pairing the source on an annulus

The annular radial test expresses the source functional as a pairing with the infrared
term. This converts the weak cancellation equation into a statement in L² on the
annulus.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource.Saturation

/-- The annular radial test turns the source dual into the infrared row. -/
theorem annularTest_source (g M : ℝ) (hM : 1 ≤ M) (z : Fock.OneParticleSpace)
    (hz : ∀ᵐ q ∂volume, q ∉ annulus M → z q = 0) :
    Integrable (fun q : Fock.Momentum => (starRingEnd ℂ) (z q)*((g/‖q‖^2 : ℝ) : ℂ)) volume ∧
    (starRingEnd ℂ) (Energy.translatedLinearSource g 0 (annularTest M hM z)) =
      ∫ q : Fock.Momentum,(starRingEnd ℂ) (z q)*((g/‖q‖^2 : ℝ) : ℂ) := by
  let f := annularTest M hM z
  have hsource := Threshold.Form.translatedLinearSource_star_integral g 0 f
  have hr := Threshold.Form.radialMap_ae f
  have heq := annularTest_radial M hM z hz
  have hi : (fun q : Fock.Momentum => (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 f q)*
      (Froehlich.Signed.formFactor g (q+0) : ℂ)) =ᵐ[volume]
      (fun q : Fock.Momentum => (starRingEnd ℂ) (z q)*((g/‖q‖^2 : ℝ) : ℂ)) := by
    filter_upwards [hr,(volume : Measure Fock.Momentum).ae_ne 0] with q hr hq
    rw [heq] at hr
    rw [hr]
    have hn : (‖q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq)
    simp only [add_zero,Froehlich.Signed.formFactor,Complex.ofReal_div,Complex.ofReal_pow,map_mul,
      Complex.conj_ofReal]
    field_simp [hn]
  exact ⟨hsource.1.congr hi,hsource.2.trans (integral_congr_ae hi)⟩

/-- The second annular source term is the Hilbert pairing with b. -/
theorem annularTest_kernelSource (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (M : ℝ) (hM : 1 ≤ M) (z : Fock.OneParticleSpace)
    (hz : ∀ᵐ q ∂volume, q ∉ annulus M → z q = 0) :
    Integrable (fun q : Fock.Momentum =>
      (starRingEnd ℂ) (Energy.oneParticleEmbedding 0 (annularTest M hM z) q)*
        (Froehlich.Signed.formFactor g (q+0) : ℂ)*(Kernel.Regularity.psi e he g hg hs 0 q : ℂ)) volume ∧
    ⟪z,Threshold.Operator.sourceVector e he g hg hs 0 (by simp)⟫_ℂ =
      ∫ q : Fock.Momentum,(starRingEnd ℂ) (Energy.oneParticleEmbedding 0 (annularTest M hM z) q)*
        (Froehlich.Signed.formFactor g (q+0) : ℂ)*(Kernel.Regularity.psi e he g hg hs 0 q : ℂ) := by
  have h := Threshold.Form.radial_inner_kernelSource_integral e he g hg hs 0 (by simp) (annularTest M hM z)
  rw [annularTest_radial M hM z hz] at h
  exact h

end WeakCoupling.GroundSource.Saturation
