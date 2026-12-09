module

public import WeakCoupling.PullThrough.Operator.InverseFieldLimitTools
public import WeakCoupling.PullThrough.Operator.InverseContinuity

/-!
# Cutoff limits of inverse fields

At a fixed reference energy, cutoff inverse fields converge in each local L² space. The
uniform operator bounds control their action on localized sources.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

local instance inverseFieldHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance inverseFieldEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance inverseFieldEndPseudoMetric (n : ℕ) : PseudoMetricSpace (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toPseudoMetricSpace
local instance inverseFieldEndPseudoMetrizable (n : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  @UniformSpace.pseudoMetrizableSpace (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n)
    (inverseFieldEndPseudoMetric n).toUniformSpace inferInstance

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
  (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
  (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

include hn in
theorem cutoffInverseField_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun k : Fock.Momentum => Cutoff.Inverse.resolvent n e (p+k) he Λ g hg hs)
      (fun k : Fock.Momentum => Resolvent.Auxiliary.resolvent n e (p+k) he g hg hs) atTop K := by
  have hb : Bornology.IsBounded ((fun k : Fock.Momentum => p+k) '' K) := by
    obtain ⟨C,hC⟩ := hK.exists_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖p‖+C,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (norm_add_le p k).trans (add_le_add le_rfl (hC k hk))
  have h := (Cutoff.Convergence.resolvent_uniform_on_bounded n e 0 hn he g hg hs
    ((fun k : Fock.Momentum => p+k) '' K) hb).comp (fun k : Fock.Momentum => p+k)
  simpa only [Function.comp_def] using h.mono (fun k hk => ⟨k,hk,rfl⟩)

include hn in
theorem cutoffInverseField_continuous (Λ : Analysis.PositiveCutoff) :
    Continuous (fun k : Fock.Momentum => Cutoff.Inverse.resolvent n e (p+k) he Λ g hg hs) :=
  (cutoffAuxiliaryResolvent_continuous n e hn he g hg hs Λ).comp (continuous_const.add continuous_id)

include hn in
theorem singularInverseField_aestronglyMeasurable (K : Set Fock.Momentum)
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) :
    AEStronglyMeasurable (fun k : Fock.Momentum => Resolvent.Auxiliary.resolvent n e (p+k) he g hg hs) (volume.restrict K) := by
  apply Analysis.Fields.limitOperatorFamily_aestronglyMeasurable (atTop : Filter ℕ) K hK
    (fun j k => Cutoff.Inverse.resolvent n e (p+k) he (Analysis.positiveNatCutoff j) g hg hs)
  · intro j
    exact (cutoffInverseField_continuous n e p hn he g hg hs (Analysis.positiveNatCutoff j)).continuousOn
  · intro k hk
    exact ((cutoffInverseField_uniform_on_bounded n e p hn he g hg hs K hKb).tendsto_at hk).comp
      Analysis.positiveNatCutoff_tendsto

def localCutoffInverseField (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (Λ : Analysis.PositiveCutoff) (F : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K)) :
    Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K) :=
  Analysis.Fields.continuousOperatorFieldAction K hK (fun k => Cutoff.Inverse.resolvent n e (p+k) he Λ g hg hs)
    (cutoffInverseField_continuous n e p hn he g hg hs Λ).continuousOn 2
    (fun k _ => Cutoff.Inverse.resolvent_norm_le n e (p+k) he Λ g hg hs) F

def localSingularInverseField (K : Set Fock.Momentum) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (F : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K)) : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K) :=
  Analysis.Fields.operatorFieldValue K hK (fun k => Resolvent.Auxiliary.resolvent n e (p+k) he g hg hs)
    (singularInverseField_aestronglyMeasurable n e p hn he g hg hs K hK hKb) 2
    (fun k _ => Resolvent.Auxiliary.resolvent_norm_le n e (p+k) he g hg hs) F

theorem localCutoffInverseField_ae (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (Λ : Analysis.PositiveCutoff) (F : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K)) :
    localCutoffInverseField n e p hn he g hg hs K hK Λ F =ᵐ[volume.restrict K]
      (fun k => Cutoff.Inverse.resolvent n e (p+k) he Λ g hg hs (F k)) :=
  Analysis.Fields.continuousOperatorFieldAction_ae K hK _ _ _ _ F

theorem localSingularInverseField_ae (K : Set Fock.Momentum) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (F : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K)) :
    localSingularInverseField n e p hn he g hg hs K hK hKb F =ᵐ[volume.restrict K]
      (fun k => Resolvent.Auxiliary.resolvent n e (p+k) he g hg hs (F k)) :=
  Analysis.Fields.operatorFieldValue_ae K hK _ _ _ _ F

theorem localCutoffInverseField_tendsto (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (hKb : Bornology.IsBounded K) (F : Lp (Hamiltonian.HighSectorSpace n) 2 (volume.restrict K)) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => localCutoffInverseField n e p hn he g hg hs K hK Λ F)
      atTop (𝓝 (localSingularInverseField n e p hn he g hg hs K hK hKb F)) := by
  exact operatorFieldValue_tendsto_of_uniform atTop K hK
    (fun Λ k => Cutoff.Inverse.resolvent n e (p+k) he Λ g hg hs)
    (fun k => Resolvent.Auxiliary.resolvent n e (p+k) he g hg hs)
    (fun Λ => (cutoffInverseField_continuous n e p hn he g hg hs Λ).continuousOn.aestronglyMeasurable hK)
    (singularInverseField_aestronglyMeasurable n e p hn he g hg hs K hK hKb) 2 2
    (fun Λ k _ => Cutoff.Inverse.resolvent_norm_le n e (p+k) he Λ g hg hs)
    (fun k _ => Resolvent.Auxiliary.resolvent_norm_le n e (p+k) he g hg hs)
    (cutoffInverseField_uniform_on_bounded n e p hn he g hg hs K hKb) F

end WeakCoupling.PullThrough.Operator
