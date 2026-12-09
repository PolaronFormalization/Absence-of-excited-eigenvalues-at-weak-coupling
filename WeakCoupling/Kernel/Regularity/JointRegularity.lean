module

public import WeakCoupling.Kernel.Regularity.ExtendedRegularity
public import WeakCoupling.Kernel.Regularity.Denominator
public import WeakCoupling.Resolvent.Regularity.SourceDerivativesComposition

/-!
# Joint regularity of the kernels

Bilinear operator evaluation and inner products combine the smooth auxiliary resolvents and source vectors into jointly smooth scalar kernel expressions.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance jointFockReal : NormedSpace ℝ Fock.Space := NormedSpace.restrictScalars ℝ ℂ _
local instance jointFockModule : Module ℝ Fock.Space := jointFockReal.toModule
local instance jointEndGroup : NormedAddCommGroup (Fock.Space →L[ℂ] Fock.Space) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance jointEndReal : NormedSpace ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Fock.Space)).toNormedSpace

/-- Real bilinearity of evaluation on the unchanged complex operator carrier. -/
theorem operatorEvaluation_bilinear : IsBoundedBilinearMap ℝ
    (fun u : (Fock.Space →L[ℂ] Fock.Space) × Fock.Space => u.1 u.2) where
  add_left T S x := rfl
  smul_left c T x := rfl
  add_right T x y := T.map_add x y
  smul_right c T x := (T.restrictScalars ℝ).map_smul c x
  bound := ⟨1,zero_lt_one,fun T x => by simpa only [one_mul] using T.le_opNorm x⟩

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem j_contDiff :
    ContDiff ℝ 3 (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      Kernel.Construction.thresholdKernelJ e he g hg hs t.1 t.2.1 t.2.2) := by
  have hh : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hs) := by
    simpa only [] using! Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs
  have hz0 : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.z e p he g hg hs) := by
    simpa only [] using! auxiliaryExtendedResolvent_contDiff 0 e (by norm_num) he g hg hs
  have hx0 : ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.extendedResolvent 2 e p he g hg hs) := by
    simpa only [] using! auxiliaryExtendedResolvent_contDiff 2 e (by norm_num) he g hg hs
  have hq : ContDiff ℝ 3 (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Resolvent.Auxiliary.groundSourceVector e t.2.1 he g hg hs) :=
    hh.comp (contDiff_fst.comp contDiff_snd)
  have hr : ContDiff ℝ 3 (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Resolvent.Auxiliary.groundSourceVector e t.2.2 he g hg hs) :=
    hh.comp (contDiff_snd.comp contDiff_snd)
  have hz : ContDiff ℝ 3 (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Resolvent.Auxiliary.z e (t.1+t.2.1+t.2.2) he g hg hs) :=
    hz0.comp ((contDiff_fst.add (contDiff_fst.comp contDiff_snd)).add (contDiff_snd.comp contDiff_snd))
  have hx : ContDiff ℝ 3 (fun t : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Resolvent.Auxiliary.x e he g hg hs t.1) := by
    exact (hx0.comp contDiff_neg).comp contDiff_fst
  have hv : ContDiff ℝ 3 (fun _ : Fock.Momentum × (Fock.Momentum × Fock.Momentum) => Fock.vacuum) := contDiff_const
  have hZ := operatorEvaluation_bilinear.contDiff.comp₂ hz (hv.sub hr)
  have hX := operatorEvaluation_bilinear.contDiff.comp₂ hx hr
  exact ((hv.sub hq).inner (𝕜 := ℂ) hZ).add (hq.inner (𝕜 := ℂ) hX)

theorem c_contDiffAt (t : Fock.Momentum × (Fock.Momentum × Fock.Momentum))
    (ht : ‖t.1‖ < 1/3) :
    ContDiffAt ℝ 3 (fun u : Fock.Momentum × (Fock.Momentum × Fock.Momentum) =>
      Kernel.Construction.thresholdKernelC e he g hg hs u.1 u.2.1 u.2.2) t := by
  exact (denominator_contDiffAt e he t ht).sub
    (j_contDiff e he g hg hs).contDiffAt

end WeakCoupling.Kernel.Regularity
