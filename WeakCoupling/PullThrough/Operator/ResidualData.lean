module

public import WeakCoupling.PullThrough.Operator.FormContinuity
public import WeakCoupling.Analysis.Fields.Operators
public import Mathlib.Topology.Metrizable.Basic

/-!
# Measurability and bounds for the residual

The cutoff form family is measurable and locally uniformly bounded in operator norm.
These estimates supply the construction data for the localized energy residual.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

local instance residualDataHighGroup (P : Fock.Momentum) (m : ℕ) :
    NormedAddCommGroup (Hamiltonian.HighEnergySpace P m) := Submodule.normedAddCommGroup (Hamiltonian.HighEnergySpace P m)
local instance residualDataEndGroup (P : Fock.Momentum) (m : ℕ) :
    NormedAddCommGroup (Hamiltonian.HighEnergySpace P m →L[ℂ] Hamiltonian.HighEnergySpace P m) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance residualDataEndMetric (P : Fock.Momentum) (m : ℕ) :
    PseudoMetricSpace (Hamiltonian.HighEnergySpace P m →L[ℂ] Hamiltonian.HighEnergySpace P m) :=
  ContinuousLinearMap.toPseudoMetricSpace
local instance residualDataEndMetrizable (P : Fock.Momentum) (m : ℕ) :
    TopologicalSpace.PseudoMetrizableSpace (Hamiltonian.HighEnergySpace P m →L[ℂ] Hamiltonian.HighEnergySpace P m) :=
  @UniformSpace.pseudoMetrizableSpace (Hamiltonian.HighEnergySpace P m →L[ℂ] Hamiltonian.HighEnergySpace P m)
    (residualDataEndMetric P m).toUniformSpace inferInstance

theorem cutoffResidualFormData (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Λ : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    ∃ M : ℝ, 0 < M ∧
      AEStronglyMeasurable (fun k : Fock.Momentum => (Cutoff.Convergence.formOperator m e 0 (p+k) hm he g Λ : Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m))
        ((volume : Measure Fock.Momentum).restrict K) ∧
      ∀ k ∈ K, ‖Cutoff.Convergence.formOperator m e 0 (p+k) hm he g Λ‖ ≤ M := by
  have hb : Bornology.IsBounded ((fun k : Fock.Momentum => p+k) '' K) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨‖p‖+R,?_⟩
    rintro _ ⟨k,hk,rfl⟩
    exact (norm_add_le p k).trans (add_le_add le_rfl (hKR k hk))
  obtain ⟨M,hpos,hbound⟩ := cutoffCommonFormOperator_bounded_on m e 0 hm he g Λ
    ((fun k : Fock.Momentum => p+k) '' K) hb
  refine ⟨M,hpos,?_,?_⟩
  · have hc := (cutoffCommonFormOperator_continuous m e 0 hm he g Λ).comp
      (continuous_const.add continuous_id : Continuous (fun k : Fock.Momentum => p+k))
    exact hc.continuousOn.aestronglyMeasurable hK
  · intro k hk
    exact hbound _ ⟨k,hk,rfl⟩

end WeakCoupling.PullThrough.Operator
