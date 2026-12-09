module

public import WeakCoupling.PullThrough.Source.SourceConvergence
public import WeakCoupling.PullThrough.Operator.RegularSourceLimit

/-!
# Local L² bounds for the form-source term

Localizing the scalar coefficient makes the right-side source term square integrable.
Its vector factor is the cutoff or singular solution of the form-source equation.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Source

def localField (K : Set Fock.Momentum) (u : Fock.Space)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 (volume.restrict K)) :
    Lp (Hamiltonian.HighSectorSpace 0) 2 (volume.restrict K) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (Hamiltonian.highSectorProject 0 (Fock.vacuum-u))).compLp
    (hv.toLp v)

theorem localField_physical (K : Set Fock.Momentum) (u : Fock.Space)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 (volume.restrict K)) :
    ∀ᵐ k ∂volume.restrict K,
      (localField K u v hv k : Fock.Space) = v k • (Fock.vacuum-u) := by
  filter_upwards [((ContinuousLinearMap.id ℂ ℂ).smulRight
    (Hamiltonian.highSectorProject 0 (Fock.vacuum-u))).coeFn_compLp (hv.toLp v),
    hv.coeFn_toLp] with k hk hvk
  change (((ContinuousLinearMap.id ℂ ℂ).smulRight
    (Hamiltonian.highSectorProject 0 (Fock.vacuum-u))).compLp (hv.toLp v) k : Fock.Space) = _
  rw [hk,hvk]
  rfl

theorem localField_continuous (K : Set Fock.Momentum)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 (volume.restrict K)) :
    Continuous (fun u : Fock.Space => localField K u v hv) := by
  let B : Hamiltonian.HighSectorSpace 0 →L[ℂ] ℂ →L[ℂ] Hamiltonian.HighSectorSpace 0 :=
    ContinuousLinearMap.smulRightL ℂ ℂ (Hamiltonian.HighSectorSpace 0) (ContinuousLinearMap.id ℂ ℂ)
  let A : Hamiltonian.HighSectorSpace 0 →L[ℂ] Lp (Hamiltonian.HighSectorSpace 0) 2 (volume.restrict K) :=
    (B.compLpL₂ 2 (volume.restrict K)).flip (hv.toLp v)
  change Continuous (fun u : Fock.Space => A (Hamiltonian.highSectorProject 0 (Fock.vacuum-u)))
  exact A.continuous.comp ((Hamiltonian.highSectorProject 0).continuous.comp (continuous_const.sub continuous_id))

theorem cutoffLocalField_tendsto (e : ℝ) (p : Fock.Momentum)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => localField K
      (Energy.embedding (-p) (Cutoff.Inverse.groundSourceSolution e p he g hg hs Λ : EnergySpace (-p)))
      (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
      ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K)) atTop
      (𝓝 (localField K (Resolvent.Auxiliary.groundSourceVector e p he g hg hs)
        (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR))) := by
  let hv := PullThrough.Operator.regularSource_local_formFactor_memLp g K hK R hKR
  have hbase := (localField_continuous K (fun k => (Froehlich.Signed.formFactor g k : ℂ)) hv).tendsto _
    |>.comp (cutoffVector_tendsto e p he g hg hs)
  apply hbase.congr'
  have hevent : ∀ᶠ Λ : Analysis.PositiveCutoff in atTop, R ≤ Λ.val := by
    exact eventually_atTop.mpr ⟨⟨max R 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩,
      fun Λ hΛ => (le_max_left R 1).trans hΛ⟩
  filter_upwards [hevent] with Λ hΛ
  unfold localField
  rw [MemLp.toLp_congr _ hv (PullThrough.Operator.localCutoffFormFactor_ae g Λ K hK R hKR hΛ)]
  rfl

end WeakCoupling.PullThrough.Source
