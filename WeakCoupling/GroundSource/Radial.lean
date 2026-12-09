module

public import WeakCoupling.GroundSource.Projections

/-!
# The radial one-particle source

Multiplying the one-particle source by the momentum norm gives an L² vector. Its square-
integrability follows from the existing one-particle energy norm.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.GroundSource

theorem oneParticleRadial_memLp (f : Energy.OneParticleSpace 0) :
    MemLp (fun k : Fock.Momentum => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 f k) 2 volume := by
  let fc : Fock.OneParticleSpace := MathPhys.WeightedL2.coordinates f
  have hm : AEStronglyMeasurable
      (fun k : Fock.Momentum => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 f k) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (Energy.oneParticleEmbedding 0 f))
  apply (Lp.memLp fc).mono hm
  have hf := MathPhys.WeightedL2.product_embedding_ae
    (Energy.oneParticleWeight_measurable 0) (Energy.oneParticleWeight_ge_one 0) f
  filter_upwards [hf] with k hk
  change (Energy.oneParticleWeight 0 k : ℂ)*Energy.oneParticleEmbedding 0 f k = fc k at hk
  rw [←hk]
  have hW0 : 0 ≤ Energy.oneParticleWeight 0 k := zero_le_one.trans (Energy.oneParticleWeight_ge_one 0 k)
  have hWsq : Energy.oneParticleWeight 0 k ^ 2 = 1+‖k‖^2 := by
    unfold Energy.oneParticleWeight
    rw [sub_zero,Real.sq_sqrt (by positivity)]
  have hW : ‖k‖ ≤ Energy.oneParticleWeight 0 k := by nlinarith [norm_nonneg k]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_norm,abs_of_nonneg hW0]
  exact mul_le_mul_of_nonneg_right hW (norm_nonneg _)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def radialVector : Fock.OneParticleSpace :=
  (oneParticleRadial_memLp (oneEnergy e he g hg hs)).toLp
    (fun k => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) k)

theorem radialVector_ae :
    radialVector e he g hg hs =ᵐ[volume]
      (fun k => (‖k‖ : ℂ)*Energy.oneParticleEmbedding 0 (oneEnergy e he g hg hs) k) :=
  (oneParticleRadial_memLp (oneEnergy e he g hg hs)).coeFn_toLp

end WeakCoupling.GroundSource
