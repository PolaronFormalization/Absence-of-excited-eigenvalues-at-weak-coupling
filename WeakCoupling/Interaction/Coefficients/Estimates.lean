module

public import MathPhys
public import WeakCoupling.Interaction.Coefficients.Basic
public import WeakCoupling.Analysis.Measure.RadialPowers
public import WeakCoupling.Analysis.L2.Representatives
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Cutoff coefficient and ultraviolet tail estimates

The cutoff coefficient belongs to the one-phonon Hilbert space. Radial
integrability bounds control its norm and the ultraviolet tail of the
singular coefficient.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace WeakCoupling.Interaction.Coefficients

def highRegion (K : ℝ) : Set _root_.Fock.Momentum := {k | K < ‖k‖}
def lowRegion (K : ℝ) : Set _root_.Fock.Momentum := {k | ‖k‖ ≤ K}

lemma highRegion_measurable (K : ℝ) : MeasurableSet (highRegion K) :=
  measurableSet_lt measurable_const measurable_norm

lemma lowRegion_measurable (K : ℝ) : MeasurableSet (lowRegion K) :=
  measurableSet_le measurable_norm measurable_const

lemma formFactor_norm_sq (α : ℝ) (hα : 0 ≤ α) (k : _root_.Fock.Momentum) :
    ‖(formFactor α k : ℂ)‖^2 = α / ‖k‖^2 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (formFactor_nonneg α k),formFactor_sq hα]

lemma cutoff_sq_lintegral (α R : ℝ) (hα : 0 ≤ α) :
    (∫⁻ k, ENNReal.ofReal (‖(cutoff α R k : ℂ)‖^2) ∂(volume : Measure _root_.Fock.Momentum)) =
      ENNReal.ofReal α * Analysis.Measure.interiorPowerIntegral 2 R := by
  let s : Set _root_.Fock.Momentum := {k | 0 < ‖k‖ ∧ ‖k‖ ≤ R}
  have hs : MeasurableSet s := (measurableSet_lt measurable_const measurable_norm).inter (lowRegion_measurable R)
  have he (k : _root_.Fock.Momentum) : ENNReal.ofReal (‖(cutoff α R k : ℂ)‖^2) =
      s.indicator (fun k => ENNReal.ofReal α * ENNReal.ofReal (‖k‖ ^ (-(2:ℝ)))) k := by
    by_cases h₀ : k = 0
    · subst k; simp [cutoff,s]
    by_cases hk : ‖k‖ ≤ R
    · have hmem : k ∈ s := ⟨norm_pos_iff.mpr h₀,hk⟩
      rw [Set.indicator_of_mem hmem,cutoff,ite_eq_left hk,formFactor_norm_sq α hα,
        Real.rpow_neg (norm_nonneg _),Real.rpow_ofNat,← ENNReal.ofReal_mul hα,div_eq_mul_inv]
    · have hmem : k ∉ s := fun h => hk h.2
      rw [Set.indicator_of_notMem hmem,cutoff,ite_eq_right hk]
      simp
  simp_rw [he]
  rw [lintegral_indicator hs,lintegral_const_mul _ (by fun_prop)]
  rfl

lemma cutoff_sq_bound (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) :
    (∫⁻ k, ENNReal.ofReal (‖(cutoff α R k : ℂ)‖^2) ∂(volume : Measure _root_.Fock.Momentum)) ≤
      ENNReal.ofReal (7*Analysis.Measure.unitBallVolume*α*R) := by
  rw [cutoff_sq_lintegral α R hα]
  refine (show ENNReal.ofReal α * Analysis.Measure.interiorPowerIntegral 2 R ≤
    ENNReal.ofReal α * ENNReal.ofReal (7*Analysis.Measure.unitBallVolume*R) by gcongr; exact Analysis.Measure.interiorPowerIntegral_two_bound hR).trans_eq ?_
  rw [← ENNReal.ofReal_mul hα]
  congr 1
  ring

lemma cutoff_memLp (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) :
    MemLp (fun k => (cutoff α R k : ℂ)) 2 (volume : Measure _root_.Fock.Momentum) := by
  have hm : AEStronglyMeasurable (fun k => (cutoff α R k : ℂ)) (volume : Measure _root_.Fock.Momentum) :=
    (Complex.continuous_ofReal.measurable.comp (cutoff_measurable α R)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr
  exact (cutoff_sq_bound α R hα hR).trans_lt ENNReal.ofReal_lt_top

def cutoffL2 (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) : Fock.OneParticleSpace :=
  (cutoff_memLp α R hα hR).toLp _

lemma cutoffL2_ae (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) :
    cutoffL2 α R hα hR =ᵐ[(volume : Measure _root_.Fock.Momentum)] fun k => (cutoff α R k : ℂ) :=
  MemLp.coeFn_toLp _

lemma cutoffL2_norm_sq (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) :
    ‖cutoffL2 α R hα hR‖^2 ≤ 7*Analysis.Measure.unitBallVolume*α*R := by
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Analysis.Measure.unitBallVolume_pos.le) hα) hR.le)).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ),ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (cutoffL2 α R hα hR)).integrable_norm_pow (p := 2) (by norm_num))
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  exact (lintegral_congr_ae ((cutoffL2_ae α R hα hR).mono
    (fun k hk => congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hk))).trans_le
      (cutoff_sq_bound α R hα hR)

def coefficientDTailENN (α K : ℝ) : ℝ≥0∞ :=
  ∫⁻ k in highRegion K, ENNReal.ofReal ((formFactor α k)^2/‖k‖^2) ∂(volume : Measure _root_.Fock.Momentum)

lemma coefficientDTailENN_eq (α K : ℝ) (hα : 0 ≤ α) :
    coefficientDTailENN α K = ENNReal.ofReal α * Analysis.Measure.exteriorPowerIntegral 4 K := by
  unfold coefficientDTailENN Analysis.Measure.exteriorPowerIntegral Analysis.Measure.radialPowerIntegral
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro k
  rw [formFactor_sq hα,div_div,← pow_add,← ENNReal.ofReal_mul hα,Real.rpow_neg (norm_nonneg _),
    Real.rpow_ofNat]
  rfl

lemma coefficientDTailENN_bound (α K : ℝ) (hα : 0 ≤ α) (hK : 0 < K) :
    coefficientDTailENN α K ≤ ENNReal.ofReal (14*Analysis.Measure.unitBallVolume*α/K) := by
  rw [coefficientDTailENN_eq α K hα]
  refine (show ENNReal.ofReal α * Analysis.Measure.exteriorPowerIntegral 4 K ≤
    ENNReal.ofReal α * ENNReal.ofReal (14*Analysis.Measure.unitBallVolume/K) by gcongr; exact Analysis.Measure.exteriorPowerIntegral_four_bound hK).trans_eq ?_
  rw [← ENNReal.ofReal_mul hα]
  congr 1
  ring

lemma coefficientDTailENN_finite (α K : ℝ) (hα : 0 ≤ α) (hK : 0 < K) :
    coefficientDTailENN α K ≠ ∞ :=
  ((coefficientDTailENN_bound α K hα hK).trans_lt ENNReal.ofReal_lt_top).ne

end WeakCoupling.Interaction.Coefficients