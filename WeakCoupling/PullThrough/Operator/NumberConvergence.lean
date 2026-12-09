module

public import WeakCoupling.PullThrough.Operator.EnergyConvergence
public import WeakCoupling.PullThrough.Operator.CutoffGraph
public import WeakCoupling.Fock.AnnihilationField

/-!
# Field limits for regular sources

The left side of the regular-source identity converges in the square-root-number norm
and in the L² norm of the annihilation field. These bounds justify the ultraviolet limit
of the physical field.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def cutoffNumberVector (F : Hamiltonian.HighSectorSpace n) (Lambda : Analysis.PositiveCutoff) : Fock.NumberFormSpace :=
  Energy.numberCoordinates (-p) (cutoffEnergyVector n e p hn he g hg hs F Lambda : EnergySpace (-p))

def numberVector (F : Hamiltonian.HighSectorSpace n) : Fock.NumberFormSpace :=
  Energy.numberCoordinates (-p) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs F : EnergySpace (-p))

theorem cutoffNumberVector_physical (F : Hamiltonian.HighSectorSpace n) (Lambda : Analysis.PositiveCutoff) :
    Fock.numberFormEmbedding (cutoffNumberVector n e p hn he g hg hs F Lambda)=
      (Cutoff.Inverse.resolvent n e p he Lambda g hg hs F : Fock.Space) := by
  rw [cutoffNumberVector,Energy.numberCoordinates_intertwines]
  have h := congrArg (fun v : Hamiltonian.HighSectorSpace n => (v : Fock.Space))
    (cutoffEnergyVector_physical n e p hn he g hg hs F Lambda)
  rw [Hamiltonian.highEnergyEmbedding_apply] at h
  exact h

theorem numberVector_physical (F : Hamiltonian.HighSectorSpace n) :
    Fock.numberFormEmbedding (numberVector n e p hn he g hg hs F)=
      (Resolvent.Auxiliary.resolvent n e p he g hg hs F : Fock.Space) := by
  rw [numberVector,Energy.numberCoordinates_intertwines]
  have h := congrArg (fun v : Hamiltonian.HighSectorSpace n => (v : Fock.Space))
    (Resolvent.Auxiliary.resolvent_solution_embedding n e p hn he g hg hs F)
  rw [Hamiltonian.highEnergyEmbedding_apply] at h
  exact h

theorem cutoffNumberVector_eq_graph (F : Hamiltonian.HighSectorSpace n) (Lambda : Analysis.PositiveCutoff) :
    cutoffNumberVector n e p hn he g hg hs F Lambda=
      Fock.Annihilation.numberCoordinates (-p) (cutoffAuxiliaryGraphCoordinate n e p hn he Lambda g hg hs F) := by
  apply Fock.numberFormEmbedding_injective
  rw [cutoffNumberVector_physical,Fock.Annihilation.numberCoordinates_embedding,cutoffAuxiliaryGraphCoordinate_physical]

theorem cutoffNumberVector_tendsto (F : Hamiltonian.HighSectorSpace n) :
    Tendsto (cutoffNumberVector n e p hn he g hg hs F) atTop
      (𝓝 (numberVector n e p hn he g hg hs F)) := by
  let N : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Fock.NumberFormSpace :=
    (Energy.numberCoordinates (-p)).comp (Hamiltonian.HighEnergySpace (-p) n).subtypeL
  have h := (N.continuous.tendsto (energyVector n e p hn he g hg hs F)).comp
    (cutoffEnergyVector_tendsto n e p hn he g hg hs F)
  have hN : N (energyVector n e p hn he g hg hs F)=
      numberVector n e p hn he g hg hs F := by
    rw [energyVector_eq_solution]
    rfl
  change Tendsto (fun Lambda : Analysis.PositiveCutoff => cutoffNumberVector n e p hn he g hg hs F Lambda)
    atTop (𝓝 (N (energyVector n e p hn he g hg hs F))) at h
  rw [hN] at h
  exact h

theorem regularCutoff_annihilation_global_tendsto (F : Hamiltonian.HighSectorSpace n) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff => Fock.annihilationField
      (Fock.Annihilation.numberCoordinates (-p) (cutoffAuxiliaryGraphCoordinate n e p hn he Lambda g hg hs F))) atTop
      (𝓝 (Fock.annihilationField (numberVector n e p hn he g hg hs F))) := by
  have h := (Fock.annihilationField.continuous.tendsto (numberVector n e p hn he g hg hs F)).comp
    (cutoffNumberVector_tendsto n e p hn he g hg hs F)
  simpa only [Function.comp_def,cutoffNumberVector_eq_graph] using h

theorem regularCutoff_annihilation_local_tendsto (F : Hamiltonian.HighSectorSpace n) (K : Set Fock.Momentum) :
    Tendsto (fun Lambda : Analysis.PositiveCutoff =>
      LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
          (cutoffAuxiliaryGraphCoordinate n e p hn he Lambda g hg hs F)))) atTop
      (𝓝 (LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K
        (Fock.annihilationField (numberVector n e p hn he g hg hs F)))) :=
  ((LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K).continuous.tendsto _).comp
    (regularCutoff_annihilation_global_tendsto n e p hn he g hg hs F)

end WeakCoupling.PullThrough.Operator
