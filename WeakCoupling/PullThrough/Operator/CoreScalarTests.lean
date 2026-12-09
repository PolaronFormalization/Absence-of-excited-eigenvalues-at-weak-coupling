module

public import WeakCoupling.PullThrough.Operator.CoreFieldTesting
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Extending local L² tests

A complex L² function on a measurable local set extends by zero to the full one-particle
space. The corresponding integral pairing agrees with the restricted pairing.
-/

@[expose] public section

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

variable (K : Set Fock.Momentum) (hK : MeasurableSet K)

def localScalarTestExtension (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) : Fock.OneParticleSpace :=
  ((memLp_indicator_iff_restrict hK.nullMeasurableSet).mpr (Lp.memLp chi)).toLp (K.indicator chi)

theorem localScalarTestExtension_ae (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    localScalarTestExtension K hK chi =ᵐ[volume] K.indicator chi :=
  MemLp.coeFn_toLp _

theorem localScalarTestExtension_restrict_ae (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    localScalarTestExtension K hK chi =ᵐ[(volume : Measure Fock.Momentum).restrict K] chi := by
  filter_upwards [ae_restrict_of_ae (s := K) (localScalarTestExtension_ae K hK chi),ae_restrict_mem hK]
    with k hk hmem
  rw [hk,Set.indicator_of_mem hmem]

theorem localScalarTestExtension_outside (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), k ∉ K → localScalarTestExtension K hK chi k=0 := by
  filter_upwards [localScalarTestExtension_ae K hK chi] with k hk
  intro hnot
  rw [hk,Set.indicator_of_notMem hnot]

theorem localScalarTestExtension_integral_restrict
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) (phi : Fock.Momentum → ℂ) :
    (∫ k in K, (starRingEnd ℂ) (localScalarTestExtension K hK chi k)*phi k)=
      ∫ k, (starRingEnd ℂ) (localScalarTestExtension K hK chi k)*phi k := by
  rw [←integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [localScalarTestExtension_outside K hK chi] with k hk
  by_cases hmem : k ∈ K
  · rw [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem,hk hmem,map_zero,zero_mul]

end WeakCoupling.PullThrough.Operator
