module

public import WeakCoupling.Energy.Domains.WeightedConjugation

/-!
# The conjugate-linear weighted isometry

The weighted-domain conjugation is additive and conjugate-linear. It therefore defines a
semilinear isometry and proves that physical complex conjugation preserves the weighted
domain.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

theorem ambientConjugation_add (n : ℕ) (u v : Fock.AmbientSector n) :
    ambientConjugation n (u+v) = ambientConjugation n u + ambientConjugation n v := by
  exact (Complex.conjCLE.toContinuousLinearMap.compLpL 2 (Fock.sectorMeasure n)).map_add u v

theorem ambientConjugation_smul (n : ℕ) (c : ℂ) (u : Fock.AmbientSector n) :
    ambientConjugation n (c • u) = (starRingEnd ℂ) c • ambientConjugation n u := by
  apply Lp.ext
  filter_upwards [ambientConjugation_ae n (c • u), ambientConjugation_ae n u,
    Lp.coeFn_smul c u, Lp.coeFn_smul ((starRingEnd ℂ) c) (ambientConjugation n u)] with k hc hu hs ht
  simp only [Pi.smul_apply, smul_eq_mul] at hs ht
  rw [hc, hs, map_mul, ht, hu]

theorem sectorConjugation_add (n : ℕ) (u v : Fock.Sector n) :
    sectorConjugation n (u+v) = sectorConjugation n u + sectorConjugation n v := by
  apply (Energy.physicalSector n).injective
  rw [map_add, sectorConjugation_physical, sectorConjugation_physical,
    sectorConjugation_physical, map_add, ambientConjugation_add]

theorem sectorConjugation_smul (n : ℕ) (c : ℂ) (u : Fock.Sector n) :
    sectorConjugation n (c • u) = (starRingEnd ℂ) c • sectorConjugation n u := by
  apply (Energy.physicalSector n).injective
  rw [map_smul, sectorConjugation_physical, sectorConjugation_physical,
    map_smul, ambientConjugation_smul]

theorem conjugation_add (u v : Fock.Space) :
    conjugation (u+v) = conjugation u + conjugation v := by
  apply lp.ext
  funext n
  exact sectorConjugation_add n (u n) (v n)

theorem conjugation_smul (c : ℂ) (u : Fock.Space) :
    conjugation (c • u) = (starRingEnd ℂ) c • conjugation u := by
  apply lp.ext
  funext n
  exact sectorConjugation_smul n c (u n)

section Weights
variable (w : ∀ n, Fock.Configuration n → ℝ)
  (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n k, 1 ≤ w n k)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, w n (fun i => k (τ i)) = w n k)

def weightedConjugationLinear :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) →ₗ⋆[ℂ]
      Analysis.WeightedDomain (weightedGraph w hw hw1 hp) where
  toFun := weightedConjugation w hw hw1 hp
  map_add' u v := by
    apply (coordinates w hw hw1 hp).injective
    change coordinates w hw hw1 hp
      ((coordinates w hw hw1 hp).symm (conjugation (coordinates w hw hw1 hp (u+v)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, map_add, conjugation_add, map_add]
    simp only [weightedConjugation, LinearIsometryEquiv.apply_symm_apply]
  map_smul' c u := by
    apply (coordinates w hw hw1 hp).injective
    change coordinates w hw hw1 hp
      ((coordinates w hw hw1 hp).symm (conjugation (coordinates w hw hw1 hp (c • u)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, conjugation_smul, map_smul]
    simp only [weightedConjugation, LinearIsometryEquiv.apply_symm_apply]

def weightedConjugationIsometry :
    Analysis.WeightedDomain (weightedGraph w hw hw1 hp) →ₗᵢ⋆[ℂ]
      Analysis.WeightedDomain (weightedGraph w hw hw1 hp) where
  toLinearMap := weightedConjugationLinear w hw hw1 hp
  norm_map' := weightedConjugation_norm w hw hw1 hp

theorem weightedDomain_conjugation_mem (u : Fock.Space)
    (hu : u ∈ (weightedGraph w hw hw1 hp).domain) :
    conjugation u ∈ (weightedGraph w hw hw1 hp).domain := by
  let x : Analysis.WeightedDomain (weightedGraph w hw hw1 hp) := ⟨u,hu⟩
  have he := weightedConjugation_physical w hw hw1 hp x
  change physicalValue w hw hw1 hp (weightedConjugation w hw hw1 hp x) = conjugation u at he
  exact he ▸ (weightedConjugation w hw hw1 hp x).property

end Weights
end WeakCoupling.Energy.Domains
