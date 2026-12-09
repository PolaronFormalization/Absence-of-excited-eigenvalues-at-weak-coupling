module

public import WeakCoupling.Cutoff.Inverse.UniformSources
public import WeakCoupling.Fock.AnnihilationField
public import WeakCoupling.Energy.Number
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Convergence after applying annihilation

The common-space source solutions converge uniformly on bounded momentum sets. Applying
the bounded energy-to-number map and then the annihilation field preserves this
convergence and gives its physical representative.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p0 : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem referenceSourceSolution_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => referenceSourceSolution n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => singularReferenceSourceSolution n e p0 p hn he g hg hsmall)
      atTop K := by
  obtain ⟨R,hR,hsub⟩ := hK.subset_closedBall_lt 0 p0
  apply (referenceSourceSolution_uniform_on_ball n e p0 hn he g hg hsmall R hR.le).mono
  intro p hp
  have hd : ‖p-p0‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hsub hp
  change ‖p0-p‖ ≤ R
  simpa only [norm_sub_rev] using hd

def energyAnnihilation (p0 : Fock.Momentum) (n : ℕ) :
    Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.annihilationField.comp ((Energy.numberCoordinates (-p0)).comp (Hamiltonian.HighEnergySpace (-p0) n).subtypeL)

theorem energyAnnihilation_physical (u : Hamiltonian.HighEnergySpace (-p0) n) :
    Fock.numberFormEmbedding (Energy.numberCoordinates (-p0) (u : EnergySpace (-p0))) =
      Energy.embedding (-p0) (u : EnergySpace (-p0)) :=
  Energy.numberCoordinates_intertwines (-p0) u

theorem referenceAnnihilation_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum =>
        energyAnnihilation p0 n (referenceSourceSolution n e p0 p hn he g hg hsmall Λ))
      (fun p : Fock.Momentum => energyAnnihilation p0 n (singularReferenceSourceSolution n e p0 p hn he g hg hsmall))
      atTop K := by
  exact (energyAnnihilation p0 n).uniformContinuous.comp_tendstoUniformlyOn
    (referenceSourceSolution_uniform_on_bounded n e p0 hn he g hg hsmall K hK)

end WeakCoupling.Cutoff.Inverse
