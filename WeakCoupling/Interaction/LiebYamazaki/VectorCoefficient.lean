module

public import WeakCoupling.Interaction.LiebYamazaki.RadialTail

/-!
# Core Vectors

Square-integrable vector form factors for the high-momentum commutator decomposition,
with explicit ultraviolet support and norm bounds.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace WeakCoupling.Interaction.LiebYamazaki

def direction (j : Fin 3) (k : Fock.Momentum) : ℂ := ((k j / ‖k‖ : ℝ) : ℂ)

theorem direction_measurable (j : Fin 3) : Measurable (direction j) :=
  Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.div measurable_norm)

theorem direction_bound (j : Fin 3) (k : Fock.Momentum) : ‖direction j k‖ ≤ 1 := by
  simp only [direction, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg k)]
  by_cases hk : ‖k‖ = 0
  · simp only [hk, div_zero, zero_le_one]
  · have hp : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk)
    apply (div_le_one hp).mpr
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j

def vectorCoefficient (Λ : ℝ) (j : Fin 3) (k : Fock.Momentum) : ℂ :=
  if ‖k‖ ≤ Λ then direction j k else 0

theorem vectorCoefficient_measurable (Λ : ℝ) (j : Fin 3) :
    Measurable (vectorCoefficient Λ j) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (direction_measurable j) measurable_const

theorem vectorCoefficient_bound (Λ : ℝ) (j : Fin 3) (k : Fock.Momentum) :
    ‖vectorCoefficient Λ j k‖ ≤ 1 := by
  unfold vectorCoefficient
  split_ifs
  · exact direction_bound j k
  · simp

def vectorL2 (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) : Fock.OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (vectorCoefficient Λ j) (vectorCoefficient_measurable Λ j)
    (Eventually.of_forall (vectorCoefficient_bound Λ j)) (radialTailL2 g L hL)

def vectorFunction (g L Λ : ℝ) (j : Fin 3) (k : Fock.Momentum) : ℂ :=
  if L < ‖k‖ ∧ ‖k‖ ≤ Λ then ((g * k j / ‖k‖^3 : ℝ) : ℂ) else 0

theorem vectorL2_ae (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    vectorL2 g L Λ hL j =ᵐ[volume] vectorFunction g L Λ j := by
  have ha := MathPhys.L2.boundedMultiplier_ae (vectorCoefficient Λ j)
    (vectorCoefficient_measurable Λ j)
    (Eventually.of_forall (vectorCoefficient_bound Λ j)) (radialTailL2 g L hL)
  filter_upwards [ha, radialTailL2_ae g L hL] with k hk hb
  have he : vectorL2 g L Λ hL j k = vectorCoefficient Λ j k • radialTail g L k :=
    hk.symm.trans (congrArg (vectorCoefficient Λ j k • ·) hb)
  rw [he]
  by_cases hlo : L < ‖k‖ <;> by_cases hhi : ‖k‖ ≤ Λ
  · have hin : L < ‖k‖ ∧ ‖k‖ ≤ Λ := ⟨hlo,hhi⟩
    simp only [vectorCoefficient, ite_eq_left hhi, direction, radialTail, ite_eq_left hlo,
      vectorFunction, ite_eq_left hin, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    have hn : ‖k‖ ≠ 0 := ne_of_gt (hL.trans hlo)
    field_simp [hn]
  · simp [vectorCoefficient, radialTail, vectorFunction, hlo, hhi]
  · simp [vectorCoefficient, radialTail, vectorFunction, hlo, hhi]
  · simp [vectorCoefficient, radialTail, vectorFunction, hlo, hhi]

theorem vectorL2_norm_le (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖vectorL2 g L Λ hL j‖ ≤ ‖radialTailL2 g L hL‖ := by
  let T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
    MathPhys.L2.boundedMultiplier (vectorCoefficient Λ j) (vectorCoefficient_measurable Λ j)
      (Eventually.of_forall (vectorCoefficient_bound Λ j))
  have hT : ‖T‖ ≤ 1 := MathPhys.L2.boundedMultiplier_opNorm_le _ _ zero_le_one _
  have hb : ‖T‖ * ‖radialTailL2 g L hL‖ ≤ ‖radialTailL2 g L hL‖ := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hT (norm_nonneg (radialTailL2 g L hL)))
  exact (T.le_opNorm (radialTailL2 g L hL)).trans hb

theorem vectorL2_norm_sq (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖vectorL2 g L Λ hL j‖^2 ≤ 14 * Analysis.Measure.unitBallVolume * g^2 / L :=
  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (vectorL2_norm_le g L Λ hL j)).trans
    (radialTailL2_norm_sq g L hL)

theorem vectorL2_bounded_support (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), Λ < ‖k‖ → vectorL2 g L Λ hL j k = 0 := by
  filter_upwards [vectorL2_ae g L Λ hL j] with k hk
  intro hout
  rw [hk]
  simp only [vectorFunction, show ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) from fun h => (not_le.mpr hout) h.2,
    ite_false]

theorem vectorL2_sum_norm_sq (g L Λ : ℝ) (hL : 0 < L) :
    (∑ j : Fin 3, ‖vectorL2 g L Λ hL j‖^2) ≤
      42 * Analysis.Measure.unitBallVolume * g^2 / L := by
  calc
    _ ≤ ∑ _j : Fin 3, (14 * Analysis.Measure.unitBallVolume * g^2 / L) :=
      Finset.sum_le_sum (fun j _ => vectorL2_norm_sq g L Λ hL j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end WeakCoupling.Interaction.LiebYamazaki