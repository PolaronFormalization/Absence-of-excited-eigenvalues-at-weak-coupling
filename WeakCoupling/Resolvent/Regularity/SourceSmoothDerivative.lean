module

public import WeakCoupling.Resolvent.Regularity.SourceJetsRemainder
public import WeakCoupling.Resolvent.Weights.FixedEnergyDerivative

/-!
# Differentiating the source in L²

Integrating the pointwise quadratic Taylor bound proves a quadratic L² remainder estimate. It identifies the coordinate derivative with the next source derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace WeakCoupling.Resolvent.Regularity

def sourceJetChartL2 (is : List (Fin 3)) (g e : ℝ) (q : Fin 3 → ℝ)
    (he : e ≤ 0) : Fock.OneParticleSpace :=
  sourceJetL2 is g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he

theorem sourceJetChartL2_ae (is : List (Fin 3)) (g e : ℝ) (q : Fin 3 → ℝ) (he : e ≤ 0) :
    (sourceJetChartL2 is g e q he : Fock.Momentum → ℂ) =ᵐ[volume]
      sourceJetChartFunction is g e q :=
  sourceJetL2_ae is g e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he

theorem sourceJetChartL2_coordinate_remainder (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (q : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) (ht : |t-q i| ≤ 1) :
    ‖sourceJetChartL2 is g e (Function.update q i t) he-
      sourceJetChartL2 is g e q he-
      (t-q i) • sourceJetChartL2 (i::is) g e q he‖ ≤
      (sourceJetRemainderCoefficient is.length*‖t-q i‖^2)*‖sourceJetChartL2 [] g e q he‖ := by
  let u := sourceJetChartL2 is g e (Function.update q i t) he
  let v := sourceJetChartL2 is g e q he
  let w := sourceJetChartL2 (i::is) g e q he
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sourceJetChartL2_ae is g e (Function.update q i t) he,
    sourceJetChartL2_ae is g e q he,sourceJetChartL2_ae (i::is) g e q he,
    sourceJetChartL2_ae [] g e q he,
    Lp.coeFn_sub (u-v) ((t-q i) • w),Lp.coeFn_sub u v,Lp.coeFn_smul (t-q i) w]
      with k hu hv hw hbase hsub hsub' hsmul
  change ‖(u-v-(t-q i) • w) k‖ ≤ _
  rw [hsub]
  change ‖(u-v) k-((t-q i) • w) k‖ ≤ _
  rw [hsub',hsmul]
  change ‖u k-v k-(t-q i) • w k‖ ≤ _
  rw [hu,hv,hw,hbase]
  simpa only [Real.norm_eq_abs] using
    sourceJetChartFunction_coordinate_remainder is g e he q i t ht k

theorem sourceJetChartL2_hasDerivAt_update (is : List (Fin 3))
    (g e : ℝ) (he : e ≤ 0) (q : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => sourceJetChartL2 is g e (Function.update q i t) he)
      (sourceJetChartL2 (i::is) g e q he) (q i) := by
  apply Resolvent.Weights.hasDerivAt_of_eventually_quadratic_remainder _ _ _
    (sourceJetRemainderCoefficient is.length*‖sourceJetChartL2 [] g e q he‖)
  have hnear : ∀ᶠ t : ℝ in 𝓝 (q i), ‖t-q i‖ < 1 :=
    (continuousAt_id.sub continuousAt_const).norm.tendsto.eventually_lt_const (by simp)
  filter_upwards [hnear] with t ht
  have h := sourceJetChartL2_coordinate_remainder is g e he q i t
    (by simpa only [Real.norm_eq_abs] using ht.le)
  calc
    _ ≤ (sourceJetRemainderCoefficient is.length*‖t-q i‖^2)*‖sourceJetChartL2 [] g e q he‖ := by
      simpa only [Function.update_eq_self] using! h
    _ = _ := by ring

end WeakCoupling.Resolvent.Regularity
