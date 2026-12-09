module

public import WeakCoupling.Energy.Domains.Reflection
public import WeakCoupling.Energy.Domains.WeightedConjugation

/-!
# Reflection between weighted domains

The sector reflections assemble into a unitary involution of Fock space. Reflecting the
weight gives a corresponding isometry between weighted domains that intertwines their
physical inclusions.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

theorem sectorReflection_opNorm (n : ℕ) : ‖sectorReflection n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [sectorReflection_norm, one_mul]

def reflection : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap sectorReflection zero_le_one sectorReflection_opNorm

theorem reflection_involutive : Function.Involutive reflection := by
  intro u
  apply lp.ext
  funext n
  exact sectorReflection_involutive n (u n)

theorem reflection_norm (u : Fock.Space) : ‖reflection u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Fock.norm_sq_eq_tsum, Fock.norm_sq_eq_tsum]
  exact tsum_congr (fun n => congrArg (fun r : ℝ => r^2) (sectorReflection_norm n (u n)))

def reflectionEquiv : Fock.Space ≃ₗᵢ[ℂ] Fock.Space :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := reflection.toLinearMap, norm_map' := reflection_norm }
    reflection_involutive.surjective

theorem reflection_physical (u : Fock.Space) (n : ℕ) :
    Energy.physicalSector n (reflection u n) =ᵐ[Fock.sectorMeasure n]
      (fun k => Energy.physicalSector n (u n) (fun i => -k i)) := by
  change Energy.physicalSector n (sectorReflection n (u n)) =ᵐ[_] _
  rw [sectorReflection_physical]
  exact ambientReflection_ae n _

section Weights
variable (w v : ∀ n, Fock.Configuration n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)
  (hv : ∀ n, Measurable (v n)) (hv1 : ∀ n k, 1 ≤ v n k)
  (hvp : ∀ n (τ : Equiv.Perm (Fin n)) k, v n (fun i => k (τ i)) = v n k)

def weightedReflection :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) ≃ₗᵢ[ℂ]
      Analysis.WeightedDomain (weightedGraph v hv hv1 hvp) :=
  ((coordinates w hw hw1 hp).trans reflectionEquiv).trans
    (coordinates v hv hv1 hvp).symm

theorem weightedReflection_physical
    (hrel : ∀ n, (fun k => v n k) =ᵐ[Fock.sectorMeasure n] (fun k => w n (fun i => -k i)))
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    physicalValue v hv hv1 hvp (weightedReflection w v hw hw1 hp hv hv1 hvp u) =
      reflection (physicalValue w hw hw1 hp u) := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have ht := coordinates_physical v hv hv1 hvp
    (weightedReflection w v hw hw1 hp hv hv1 hvp u) n
  have he : coordinates v hv hv1 hvp
      (weightedReflection w v hw hw1 hp hv hv1 hvp u) =
        reflection (coordinates w hw hw1 hp u) := by
    change coordinates v hv hv1 hvp
      ((coordinates v hv hv1 hvp).symm
        (reflectionEquiv (coordinates w hw hw1 hp u))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [he] at ht
  have hs := (configurationNegation_preserving n).quasiMeasurePreserving.ae
    (coordinates_physical w hw hw1 hp u n)
  filter_upwards [ht, hs, hrel n,
    reflection_physical (coordinates w hw hw1 hp u) n,
    reflection_physical (physicalValue w hw hw1 hp u) n] with k ht hs hr hf hu
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hv1 n k))))
  rw [ht, hf, hu, hr]
  exact hs.symm

end Weights
end WeakCoupling.Energy.Domains
