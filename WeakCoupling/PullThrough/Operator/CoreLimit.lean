module

public import WeakCoupling.PullThrough.Operator.CoreLocalTesting
public import WeakCoupling.PullThrough.Operator.GraphAction
public import WeakCoupling.PullThrough.Operator.EnergyField
public import WeakCoupling.Analysis.Fields.Operators

/-!
# Bounded tests in the graph limit

Bounded tests pass through approximation in the free graph norm. The relevant limits are
the shifted physical outputs and the localized energy-valued annihilation fields.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def localL2TestFunctional (K : Set Fock.Momentum)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w : V) :
    Lp V 2 ((volume : Measure Fock.Momentum).restrict K) →L[ℂ] ℂ :=
  (innerSL ℂ chi).comp ((innerSL ℂ w).compLpL 2 ((volume : Measure Fock.Momentum).restrict K))

theorem localL2TestFunctional_integral (K : Set Fock.Momentum)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w : V)
    (F : Lp V 2 ((volume : Measure Fock.Momentum).restrict K)) :
    localL2TestFunctional K chi w F =
      ∫ k in K, (starRingEnd ℂ) (chi k)*⟪w,F k⟫_ℂ := by
  change ⟪chi,(innerSL ℂ w).compLp F⟫_ℂ=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(innerSL ℂ w).coeFn_compLp F] with k hk
  rw [hk]
  simp only [RCLike.inner_apply',innerSL_apply_apply]

theorem localL2TestFunctional_norm_le (K : Set Fock.Momentum)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w : V) :
    ‖localL2TestFunctional K chi w‖ ≤ ‖chi‖*‖w‖ := by
  calc
    _ ≤ ‖innerSL ℂ chi‖*‖(innerSL ℂ w).compLpL 2 ((volume : Measure Fock.Momentum).restrict K)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖innerSL ℂ chi‖*‖innerSL ℂ w‖ := mul_le_mul_of_nonneg_left
      ((innerSL ℂ w).norm_compLpL_le) (innerSL ℂ chi).opNorm_nonneg
    _ = _ := by rw [innerSL_apply_norm,innerSL_apply_norm]

theorem localL2TestFunctional_tendsto {i : Type*} (l : Filter i) (K : Set Fock.Momentum)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w : V)
    (F : i → Lp V 2 ((volume : Measure Fock.Momentum).restrict K))
    (f : Lp V 2 ((volume : Measure Fock.Momentum).restrict K)) (hF : Tendsto F l (𝓝 f)) :
    Tendsto (fun j => ∫ k in K, (starRingEnd ℂ) (chi k)*⟪w,F j k⟫_ℂ) l
      (𝓝 (∫ k in K, (starRingEnd ℂ) (chi k)*⟪w,f k⟫_ℂ)) := by
  have h := ((localL2TestFunctional K chi w).continuous.tendsto f).comp hF
  simpa only [Function.comp_def,localL2TestFunctional_integral] using h

theorem freeGraph_energyField_tendsto (P : Fock.Momentum) (m : ℕ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (xs : ℕ → Energy.GraphSpace P)
    (x : Energy.GraphSpace P) (hxs : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun j => restrictedHighEnergyFieldMap P m K hK R hR hKR (xs j)) atTop
      (𝓝 (restrictedHighEnergyFieldMap P m K hK R hR hKR x)) :=
  ((restrictedHighEnergyFieldMap P m K hK R hR hKR).continuous.tendsto x).comp hxs

def cutoffGraphTestRHS (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Lambda : Analysis.PositiveCutoff)
    (e : ℝ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w : Fock.Core.domain) :
    Energy.GraphSpace P →L[ℂ] ℂ :=
  (innerSL ℂ (Fock.Field.creationRestriction (localScalarTestExtension K hK chi) (Fock.Core.numberLift w))).comp
    (cutoffShiftFreeGraphAction g P n Lambda e) -
    (∫ k in K, (starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k) •
      ((innerSL ℂ (w : Fock.Space)).comp (Energy.graphEmbedding P))

theorem cutoffGraphTestRHS_core (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Lambda : Analysis.PositiveCutoff)
    (e : ℝ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (w u : Fock.Core.domain) :
    cutoffGraphTestRHS g P n Lambda e K hK chi w (Fock.Core.graphLift P u)=
      ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) (Fock.Core.numberLift w),
        (Fock.Commutators.coreProjectedCutoffShiftAction g P n Lambda e u : Fock.Space)⟫_ℂ-
      ∫ k in K, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),(u : Fock.Space)⟫_ℂ := by
  change ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) (Fock.Core.numberLift w),
    cutoffShiftFreeGraphAction g P n Lambda e (Fock.Core.graphLift P u)⟫_ℂ-
      (∫ k in K, (starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(w : Fock.Space),Energy.graphEmbedding P (Fock.Core.graphLift P u)⟫_ℂ=_
  rw [cutoffShiftFreeGraphAction_core,Fock.Core.graphLift_embedding,integral_mul_const]

end WeakCoupling.PullThrough.Operator
