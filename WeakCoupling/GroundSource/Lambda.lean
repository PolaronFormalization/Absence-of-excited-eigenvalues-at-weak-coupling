module

public import WeakCoupling.GroundSource.Projections
public import WeakCoupling.Kernel.Regularity.KernelDefinitions
public import WeakCoupling.Kernel.Construction.KernelMeasurability
public import WeakCoupling.Kernel.Construction.BoundsKernels

/-!
# The real scalar source function

At zero total momentum, the pull-through identity expresses annihilation of the ground
source through a real scalar function lambda. This function uses the previously
constructed auxiliary kernel.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def numberVector : Fock.NumberFormSpace :=
  Energy.numberCoordinates 0 (energy e he g hg hs : EnergySpace 0)

theorem numberVector_eq : numberVector e he g hg hs = PullThrough.Source.numberVector e 0 he g hg hs := by
  apply Fock.numberFormEmbedding_injective
  rw [numberVector,Energy.numberCoordinates_intertwines,
    energy_physical,PullThrough.Source.numberVector_physical]

theorem zero_pull_through_local (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
      (Fock.annihilationField (numberVector e he g hg hs)) =
    (Hamiltonian.HighSectorSpace 0).subtypeL.compLp
      (PullThrough.Operator.localSingularInverseField 0 e 0 (by norm_num) he g hg hs K hK hKb
        (PullThrough.Source.localField K (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)
          (fun k => (Froehlich.Signed.formFactor g k : ℂ))
          (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR))) := by
  rw [numberVector_eq]
  exact PullThrough.Source.pullthrough_local e 0 he g hg hs K hK hKb R hKR

theorem zero_pull_through :
    ∀ᵐ k ∂volume, Fock.annihilationField (numberVector e he g hg hs) k =
      (Froehlich.Signed.formFactor g k : ℂ) • Resolvent.Auxiliary.z e k he g hg hs
        (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs) := by
  rw [numberVector_eq]
  simpa only [zero_add] using PullThrough.Source.pullthrough_global e 0 he g hg hs

def lambda (k : Fock.Momentum) : ℝ := (Kernel.Construction.thresholdKernelJ e he g hg hs 0 k 0).re

theorem lambda_ofReal (k : Fock.Momentum) :
    (lambda e he g hg hs k : ℂ) = Kernel.Construction.thresholdKernelJ e he g hg hs 0 k 0 :=
  Kernel.Regularity.j_ofReal_re e he g hg hs 0 k 0

theorem lambda_physical (k : Fock.Momentum) :
    (lambda e he g hg hs k : ℂ) =
      ⟪Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e k he g hg hs,
        Resolvent.Auxiliary.z e k he g hg hs (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)⟫_ℂ +
      ⟪Resolvent.Auxiliary.groundSourceVector e k he g hg hs,
        Resolvent.Auxiliary.x e he g hg hs 0 (Resolvent.Auxiliary.groundSourceVector e 0 he g hg hs)⟫_ℂ := by
  rw [lambda_ofReal]
  simp only [Kernel.Construction.thresholdKernelJ,zero_add,add_zero]

theorem lambda_continuous : Continuous (lambda e he g hg hs) := by
  have hm : Continuous (fun k : Fock.Momentum => ((0 : Fock.Momentum),(k,(0 : Fock.Momentum)))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have hJ : Continuous (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      Kernel.Construction.thresholdKernelJ e he g hg hs t.1 t.2.1 t.2.2) :=
    Kernel.Construction.thresholdKernelJ_continuous e he g hg hs
  have hcomposed := hJ.comp hm
  have hsection : Continuous (fun k : Fock.Momentum => Kernel.Construction.thresholdKernelJ e he g hg hs 0 k 0) := by
    simpa only [Function.comp_def] using! hcomposed
  change Continuous (fun k : Fock.Momentum => (Kernel.Construction.thresholdKernelJ e he g hg hs 0 k 0).re)
  exact Complex.continuous_re.comp hsection

theorem kernelConstant_zero_lambda : Kernel.Regularity.constant e he g hg hs 0 =
    (1+e)⁻¹-lambda e he g hg hs 0 := by
  simp only [Kernel.Regularity.constant,Kernel.Construction.thresholdKernelC,lambda,Complex.sub_re,Complex.ofReal_re,
    norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero]

theorem kernelPsi_zero_lambda (k : Fock.Momentum) : Kernel.Regularity.psi e he g hg hs 0 k =
    lambda e he g hg hs 0-lambda e he g hg hs k := by
  unfold Kernel.Regularity.psi
  rw [kernelConstant_zero_lambda]
  simp only [Kernel.Construction.thresholdKernelC,lambda,Complex.sub_re,Complex.ofReal_re,
    norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero]
  ring

theorem lambda_uniform_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) (k : Fock.Momentum),
      |lambda e he g hg hs k| ≤ C := by
  obtain ⟨C,hC,hBound⟩ := Kernel.Construction.thresholdKernels_uniform_bound
  refine ⟨C,hC,?_⟩
  intro e he g hg hs k
  exact (Complex.abs_re_le_norm (Kernel.Construction.thresholdKernelJ e he g hg hs 0 k 0)).trans
    ((hBound g e he hg hs 0 k 0 (by simp)).1)

end WeakCoupling.GroundSource
