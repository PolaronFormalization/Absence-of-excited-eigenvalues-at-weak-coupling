module

public import WeakCoupling.Kernel.Construction.FormKernelIntegrability
public import WeakCoupling.Kernel.Construction.KernelConvergence
public import WeakCoupling.Kernel.Construction.BoundsCutoffCoefficient
public import WeakCoupling.Kernel.Construction.BoundsDiagonalLimit

/-!
# Removing the cutoff in the kernel integral

Pointwise kernel convergence and an integrable source-product majorant give convergence of the double kernel integrals along all positive ultraviolet cutoffs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (P : Fock.Momentum)

def thresholdJProduct (f h : Energy.OneParticleSpace P) (x : Fock.Momentum × Fock.Momentum) : ℂ :=
  (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.formFactor g x.1 : ℂ) *
    thresholdKernelJ e he g hg hs P (x.1-P) (x.2-P) * (Froehlich.Signed.formFactor g x.2 : ℂ) *
      Energy.oneParticleEmbedding P h x.2

def cutoffThresholdJProduct (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P) (x : Fock.Momentum × Fock.Momentum) : ℂ :=
  (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ) *
    cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ) *
      Energy.oneParticleEmbedding P h x.2

private theorem cutoffJProduct_bound (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ (Λ : Analysis.PositiveCutoff) (q r : Fock.Momentum),
      ‖cutoffThresholdKernelJ e he g hg hs Λ P q r‖ ≤ C)
    (Λ : Analysis.PositiveCutoff) (f h : Energy.OneParticleSpace P) (x : Fock.Momentum × Fock.Momentum) :
    ‖cutoffThresholdJProduct e he g hg hs P Λ f h x‖ ≤
      C * ((‖Energy.oneParticleEmbedding P f x.1‖ * ‖(Froehlich.Signed.formFactor g x.1 : ℂ)‖) *
        (‖Energy.oneParticleEmbedding P h x.2‖ * ‖(Froehlich.Signed.formFactor g x.2 : ℂ)‖)) := by
  have h1 := cutoffCoefficient_norm_le g Λ x.1
  have h2 := cutoffCoefficient_norm_le g Λ x.2
  have hj := hJ Λ (x.1-P) (x.2-P)
  have ha := mul_le_mul h1 hj (norm_nonneg _) (norm_nonneg (Froehlich.Signed.formFactor g x.1 : ℂ))
  have hb := mul_le_mul ha h2 (norm_nonneg _)
    (mul_nonneg (norm_nonneg (Froehlich.Signed.formFactor g x.1 : ℂ)) hC)
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (norm_nonneg (Energy.oneParticleEmbedding P h x.2)))
    (norm_nonneg (Energy.oneParticleEmbedding P f x.1))
  calc
    _ = ‖Energy.oneParticleEmbedding P f x.1‖ *
        ((‖(Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ)‖ *
          ‖cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P)‖ *
            ‖(Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ)‖) * ‖Energy.oneParticleEmbedding P h x.2‖) := by
      simp only [cutoffThresholdJProduct,norm_mul,Complex.norm_conj]
      ring
    _ ≤ _ := hc
    _ = _ := by ring

theorem cutoffThresholdKernel_integral_tendsto (hP : ‖P‖ ≤ 1/4)
    (f h : Energy.OneParticleSpace P) :
    Tendsto (fun Λ : Analysis.PositiveCutoff =>
      ∫ x : Fock.Momentum × Fock.Momentum, cutoffThresholdJProduct e he g hg hs P Λ f h x ∂volume.prod volume)
      atTop (𝓝 (∫ x : Fock.Momentum × Fock.Momentum, thresholdJProduct e he g hg hs P f h x ∂volume.prod volume)) := by
  let : (atTop : Filter Analysis.PositiveCutoff).IsCountablyGenerated :=
    cutoff_atTop_countablyGenerated
  obtain ⟨C,hC,hBound⟩ := thresholdKernels_uniform_bound
  let M := fun x : Fock.Momentum × Fock.Momentum =>
    C * ((‖Energy.oneParticleEmbedding P f x.1‖ * ‖(Froehlich.Signed.formFactor g x.1 : ℂ)‖) *
      (‖Energy.oneParticleEmbedding P h x.2‖ * ‖(Froehlich.Signed.formFactor g x.2 : ℂ)‖))
  have hM : Integrable M (volume.prod volume) := formSource_double_majorant_integrable g P f h C
  apply tendsto_integral_filter_of_dominated_convergence M
  · exact Eventually.of_forall fun Λ =>
      (cutoffThresholdKernelJ_form_integrable e he g hg hs P hP Λ f h).aestronglyMeasurable
  · exact Eventually.of_forall fun Λ => Eventually.of_forall fun x =>
      cutoffJProduct_bound e he g hg hs P C hC.le
        (fun Λ q r => ((hBound g e he hg hs P q r hP).2.2 Λ).1) Λ f h x
  · exact hM
  · exact Eventually.of_forall fun x => by
      have hv1 := cutoffCoefficient_tendsto g x.1
      have hv2 := cutoffCoefficient_tendsto g x.2
      have hJ := cutoffThresholdKernelJ_tendsto e he g hg hs P (x.1-P) (x.2-P)
      have hf0 : Tendsto (fun _ : Analysis.PositiveCutoff =>
          (starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1)) atTop
          (𝓝 ((starRingEnd ℂ) (Energy.oneParticleEmbedding P f x.1))) := tendsto_const_nhds
      have hh0 : Tendsto (fun _ : Analysis.PositiveCutoff => Energy.oneParticleEmbedding P h x.2)
          atTop (𝓝 (Energy.oneParticleEmbedding P h x.2)) := tendsto_const_nhds
      have hlim := (((hf0.mul hv1).mul hJ).mul hv2).mul hh0
      simpa only [cutoffThresholdJProduct,thresholdJProduct] using hlim

end WeakCoupling.Kernel.Construction
