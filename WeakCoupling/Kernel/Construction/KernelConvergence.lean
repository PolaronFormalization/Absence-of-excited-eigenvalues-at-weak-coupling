module

public import WeakCoupling.Kernel.Construction.KernelDefinitions
public import WeakCoupling.PullThrough.Source.SourceConvergence
public import WeakCoupling.Cutoff.Convergence.PhysicalResolvent

/-!
# Convergence of the scalar kernels

Operator-norm convergence of the cutoff resolvents and norm convergence of the source vectors imply pointwise convergence of the scalar kernels at fixed parameters.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Kernel.Construction

private theorem extended_tendsto (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => Cutoff.Inverse.extendedResolvent n e p he Lambda g hg hs)
      atTop (𝓝 (Resolvent.Auxiliary.extendedResolvent n e p he g hg hs)) := by
  let I : Hamiltonian.HighSectorSpace n →L[ℂ] Fock.Space := (Hamiltonian.HighSectorSpace n).subtypeL
  let Q : Fock.Space →L[ℂ] Hamiltonian.HighSectorSpace n := Hamiltonian.highSectorProject n
  let B : (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) → (Fock.Space →L[ℂ] Fock.Space) :=
    fun T => I.comp (T.comp Q)
  have hpre : Continuous (fun T : Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n => T.comp Q) :=
    continuous_id.clm_comp_const Q
  have hB : Continuous B := hpre.const_clm_comp I
  have hR : Tendsto (fun Lambda : Analysis.PositiveCutoff => Cutoff.Inverse.resolvent n e p he Lambda g hg hs)
      atTop (𝓝 (Resolvent.Auxiliary.resolvent n e p he g hg hs)) :=
    (Cutoff.Convergence.resolvent_uniform_on_bounded n e 0 hn he g hg hs {p}
      Bornology.isBounded_singleton).tendsto_at (Set.mem_singleton p)
  have h := (hB.tendsto (Resolvent.Auxiliary.resolvent n e p he g hg hs)).comp hR
  exact h

private theorem apply_tendsto
    (T : Analysis.PositiveCutoff → Fock.Space →L[ℂ] Fock.Space)
    (S : Fock.Space →L[ℂ] Fock.Space)
    (v : Analysis.PositiveCutoff → Fock.Space) (w : Fock.Space)
    (hT : Tendsto T atTop (𝓝 S)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun Lambda => T Lambda (v Lambda)) atTop (𝓝 (S w)) :=
  (((ContinuousLinearMap.id ℂ (Fock.Space →L[ℂ] Fock.Space)).continuous₂).tendsto (S,w)).comp
    (hT.prodMk_nhds hv)

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem cutoffThresholdKernelJ_tendsto (P q r : Fock.Momentum) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => cutoffThresholdKernelJ e he g hg hs Lambda P q r)
      atTop (𝓝 (thresholdKernelJ e he g hg hs P q r)) := by
  have hq : Tendsto (fun Lambda => cutoffThresholdSourceVector e he g hg hs Lambda q) atTop
      (𝓝 (Resolvent.Auxiliary.groundSourceVector e q he g hg hs)) := PullThrough.Source.cutoffVector_tendsto e q he g hg hs
  have hr : Tendsto (fun Lambda => cutoffThresholdSourceVector e he g hg hs Lambda r) atTop
      (𝓝 (Resolvent.Auxiliary.groundSourceVector e r he g hg hs)) := PullThrough.Source.cutoffVector_tendsto e r he g hg hs
  have hZ := extended_tendsto 0 e (P+q+r) (by norm_num) he g hg hs
  have hX := extended_tendsto 2 e (-P) (by norm_num) he g hg hs
  have hOq : Tendsto (fun Lambda => Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Lambda q)
      atTop (𝓝 (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e q he g hg hs)) := tendsto_const_nhds.sub hq
  have hOr : Tendsto (fun Lambda => Fock.vacuum-cutoffThresholdSourceVector e he g hg hs Lambda r)
      atTop (𝓝 (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs)) := tendsto_const_nhds.sub hr
  have hleft := hOq.inner (𝕜 := ℂ) (apply_tendsto _ _ _ _ hZ hOr)
  have hright := hq.inner (𝕜 := ℂ) (apply_tendsto _ _ _ _ hX hr)
  exact hleft.add hright

theorem cutoffThresholdKernelC_tendsto (P q r : Fock.Momentum) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => cutoffThresholdKernelC e he g hg hs Lambda P q r)
      atTop (𝓝 (thresholdKernelC e he g hg hs P q r)) := by
  exact tendsto_const_nhds.sub (cutoffThresholdKernelJ_tendsto e he g hg hs P q r)

end WeakCoupling.Kernel.Construction
