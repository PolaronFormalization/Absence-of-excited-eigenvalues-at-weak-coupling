module

public import WeakCoupling.Energy.Domains.WeightedSymmetries

/-!
# Conjugation on weighted Fock domains

Sector conjugations assemble into an isometric involution of Fock space. Real weights
allow this involution to act on the weighted domain, with the expected pointwise
physical action.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

def conjugation (u : Fock.Space) : Fock.Space :=
  ⟨fun n => sectorConjugation n (u n), (Analysis.memℓp_two_iff_sq _).mpr (by
    simpa only [sectorConjugation_norm] using (Analysis.memℓp_two_iff_sq _).mp u.property)⟩

theorem conjugation_norm (u : Fock.Space) : ‖conjugation u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Fock.norm_sq_eq_tsum, Fock.norm_sq_eq_tsum]
  exact tsum_congr (fun n => congrArg (fun r : ℝ => r^2) (sectorConjugation_norm n (u n)))

theorem conjugation_physical (u : Fock.Space) (n : ℕ) :
    Energy.physicalSector n (conjugation u n) =ᵐ[Fock.sectorMeasure n]
      (fun k => (starRingEnd ℂ) (Energy.physicalSector n (u n) k)) := by
  change Energy.physicalSector n (sectorConjugation n (u n)) =ᵐ[_] _
  rw [sectorConjugation_physical]
  exact ambientConjugation_ae n _

theorem conjugation_involutive : Function.Involutive conjugation := by
  intro u
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  filter_upwards [conjugation_physical (conjugation u) n,
    conjugation_physical u n] with k hk hu
  rw [hk, hu, starRingEnd_self_apply]

section Weights
variable (w : ∀ n, Fock.Configuration n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)

theorem coordinates_physical
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) (n : ℕ) :
    (fun k => (w n k : ℂ) * Energy.physicalSector n (physicalValue w hw hw1 hp u n) k)
      =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n (coordinates w hw hw1 hp u n) := by
  let a : (weightedGraph w hw hw1 hp).domain := u
  let s := lp.directSumInput (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n
  have he := (lp.directSum_apply (E := Fock.Sector)
    (Energy.sectorWeightPartial (sectorWeightGraph w hw hw1 hp)) a n).symm
  change (sectorWeightGraph w hw hw1 hp n).product s =
    coordinates w hw hw1 hp u n at he
  have h := sectorWeightProduct_ae w hw hw1 hp n s
  rw [he] at h
  have hs : (s : Fock.Sector n) = physicalValue w hw hw1 hp u n := rfl
  rw [hs] at h
  simpa only [smul_eq_mul] using h

def weightedConjugation (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) :=
  (coordinates w hw hw1 hp).symm
    (conjugation (coordinates w hw hw1 hp u))

theorem weightedConjugation_norm (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    ‖weightedConjugation w hw hw1 hp u‖ = ‖u‖ := by
  change ‖(coordinates w hw hw1 hp).symm
    (conjugation (coordinates w hw hw1 hp u))‖ = _
  rw [LinearIsometryEquiv.norm_map, conjugation_norm, LinearIsometryEquiv.norm_map]

theorem weightedConjugation_involutive : Function.Involutive (weightedConjugation w hw hw1 hp) := by
  intro u
  change (coordinates w hw hw1 hp).symm (conjugation
    (coordinates w hw hw1 hp ((coordinates w hw hw1 hp).symm
      (conjugation (coordinates w hw hw1 hp u))))) = u
  rw [LinearIsometryEquiv.apply_symm_apply, conjugation_involutive,
    LinearIsometryEquiv.symm_apply_apply]

theorem weightedConjugation_physical
    (u : Analysis.WeightedDomain (weightedGraph w hw hw1 hp)) :
    physicalValue w hw hw1 hp (weightedConjugation w hw hw1 hp u) =
      conjugation (physicalValue w hw hw1 hp u) := by
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have hc := coordinates_physical w hw hw1 hp (weightedConjugation w hw hw1 hp u) n
  have he : coordinates w hw hw1 hp (weightedConjugation w hw hw1 hp u) =
      conjugation (coordinates w hw hw1 hp u) :=
    (coordinates w hw hw1 hp).apply_symm_apply _
  rw [he] at hc
  filter_upwards [hc, coordinates_physical w hw hw1 hp u n,
    conjugation_physical (coordinates w hw hw1 hp u) n,
    conjugation_physical (physicalValue w hw hw1 hp u) n] with k hc hu hf hv
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hw1 n k))))
  rw [hc, hf, ← hu, hv, map_mul, Complex.conj_ofReal]

end Weights
end WeakCoupling.Energy.Domains
