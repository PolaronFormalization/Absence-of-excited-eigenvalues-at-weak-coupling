module

public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.Cutoff.Inverse.InverseBounds
public import WeakCoupling.Energy.Source

/-!
# Uniform bounds for cutoff sources

The cutoff source functional has a uniform energy-dual norm bound. The inverse form therefore gives source-vector bounds independent of the ultraviolet cutoff and momentum.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.Kernel.Construction

theorem cutoffSourceLoad_norm_le (g Lambda : ℝ) (P : Fock.Momentum) :
    ‖Energy.cutoffSourceLoad g P Lambda‖ ≤ ‖Energy.oneParticleSourceLoad g P‖ := by
  apply (Energy.fockWeightedSourceLoad_norm_le P (fun k => (Froehlich.Signed.cutoffFormFactor g Lambda k : ℂ))
    (Energy.cutoffSource_quotient_memLp g Lambda P)).trans
  change ‖Energy.weightedSourceLoad (Energy.oneParticleWeight P) (fun k => (Froehlich.Signed.cutoffFormFactor g Lambda k : ℂ)) _‖ ≤
    ‖Energy.weightedSourceLoad (Energy.oneParticleWeight P) (fun k => (Froehlich.Signed.formFactor g k : ℂ)) _‖
  rw [Energy.weightedSourceLoad_norm,Energy.weightedSourceLoad_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Energy.weightedSourceCoordinate_ae (Energy.oneParticleWeight P)
      (fun k => (Froehlich.Signed.cutoffFormFactor g Lambda k : ℂ)) (Energy.cutoffSource_quotient_memLp g Lambda P),
    Energy.weightedSourceCoordinate_ae (Energy.oneParticleWeight P)
      (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (Energy.source_quotient_memLp g P)] with k hc hs
  rw [hc,hs]
  by_cases hk : ‖k‖ ≤ Lambda
  · simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_left hk,le_refl]
  · simp only [Froehlich.Signed.cutoffFormFactor,ite_eq_right hk,Complex.ofReal_zero,zero_div,norm_zero]
    exact norm_nonneg _

theorem cutoffThresholdSourceVector_norm_le (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum) :
    ‖cutoffThresholdSourceVector e he g hg hs Lambda p‖ ≤ 6*‖Energy.oneParticleSourceLoad g (-p)‖ := by
  let F := Cutoff.Inverse.sourceLoad g (-p) 1 Lambda.val
  let A := Cutoff.Inverse.energyInverse 1 e p (by norm_num) he g hg hs Lambda
  have hF : ‖F‖ ≤ ‖Energy.cutoffSourceLoad g (-p) Lambda.val‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (Energy.cutoffSourceLoad g (-p) Lambda.val).le_opNorm (x : EnergySpace (-p))
  have hE : ‖cutoffThresholdSourceVector e he g hg hs Lambda p‖ ≤
      ‖Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda‖ := by
    have hn : ‖(Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))‖ =
        ‖Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda‖ := rfl
    have hm : ‖Energy.embedding (-p)‖ *
        ‖(Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))‖ ≤
        ‖(Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))‖ := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (Energy.embedding_opNorm (-p))
        (norm_nonneg (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))))
    exact ((Energy.embedding (-p)).le_opNorm
      (Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda : EnergySpace (-p))).trans (hm.trans_eq hn)
  have hsol : A (Analysis.Forms.loadRiesz F) = Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda :=
    Cutoff.Inverse.energyInverse_load 1 e p (by norm_num) he g hg hs Lambda F
  calc
    _ ≤ ‖Cutoff.Inverse.groundSourceSolution e p he g hg hs Lambda‖ := hE
    _ = ‖A (Analysis.Forms.loadRiesz F)‖ := congrArg norm hsol.symm
    _ ≤ ‖A‖*‖Analysis.Forms.loadRiesz F‖ := A.le_opNorm _
    _ ≤ 6*‖F‖ := mul_le_mul (Cutoff.Inverse.energyInverse_norm_le 1 e p (by norm_num) he g hg hs Lambda)
      (le_of_eq (Analysis.Forms.loadRiesz_norm F)) (norm_nonneg _) (by norm_num)
    _ ≤ 6*‖Energy.oneParticleSourceLoad g (-p)‖ := mul_le_mul_of_nonneg_left
      (hF.trans (cutoffSourceLoad_norm_le g Lambda.val (-p))) (by norm_num)

theorem cutoffThresholdSourceVector_uniform : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (Lambda : Analysis.PositiveCutoff) (p : Fock.Momentum),
      ‖cutoffThresholdSourceVector e he g hg hs Lambda p‖ ≤ C*|g| := by
  obtain ⟨Cv,hCv,hv⟩ := Energy.sourceLoads_uniform_bound
  refine ⟨6*Real.sqrt Cv+1,by positivity,?_⟩
  intro g e he hg hs Lambda p
  have hL : ‖Energy.oneParticleSourceLoad g (-p)‖ ≤ Real.sqrt Cv*|g| := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg g))).mp
    rw [mul_pow,Real.sq_sqrt hCv.le,sq_abs]
    exact (hv g (-p)).1
  exact (cutoffThresholdSourceVector_norm_le e he g hg hs Lambda p).trans
    ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans (by nlinarith [abs_nonneg g]))

end WeakCoupling.Kernel.Construction
