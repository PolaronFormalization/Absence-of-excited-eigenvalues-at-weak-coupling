module

public import WeakCoupling.Symmetry.NumberMaps
public import WeakCoupling.Fock.Core.Fields

/-!
# Field Conjugation

Conjugation covariance of the Bochner annihilation field.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

def fockConjugationIsometry : Fock.Space →ₗᵢ⋆[ℂ] Fock.Space where
  toLinearMap :=
    { toFun := Energy.Domains.conjugation
      map_add' := Energy.Domains.conjugation_add
      map_smul' := Energy.Domains.conjugation_smul }
  norm_map' := Energy.Domains.conjugation_norm

def conjugateFockField :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) →L⋆[ℂ]
      Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  fockConjugationIsometry.toContinuousLinearMap.compLpL 2 volume

theorem annihilationField_conjugation (x : Fock.NumberFormSpace) :
    Fock.annihilationField (numberConjugation x) = conjugateFockField (Fock.annihilationField x) := by
  have ha := Fock.annihilationField_representative_common_ae x
  have hj := Fock.annihilationField_representative_common_ae (numberConjugation x)
  rw [numberConjugation_intertwines] at hj
  have hi (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae
      (Energy.Domains.conjugation_physical (Fock.numberFormEmbedding x) (n+1)))
  apply Lp.ext
  filter_upwards [ha, hj, ae_all_iff.mpr hi,
    fockConjugationIsometry.toContinuousLinearMap.coeFn_compLp (Fock.annihilationField x)] with k ha hj hi hfield
  have he : conjugateFockField (Fock.annihilationField x) k = Energy.Domains.conjugation (Fock.annihilationField x k) := hfield
  rw [he]
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have han := ha n
  have hjn := hj n
  rw [Fock.Core.kernelRepresentative_physical] at han hjn
  filter_upwards [han, hjn, hi n, Energy.Domains.conjugation_physical (Fock.annihilationField x k) n]
    with K ha hj hi hr
  change Energy.physicalSector (n+1) (Energy.Domains.conjugation (Fock.numberFormEmbedding x) (n+1))
      ((Fock.splitCoordinates n 0).symm (k,K)) =
    (starRingEnd ℂ) (Energy.physicalSector (n+1) (Fock.numberFormEmbedding x (n+1))
      ((Fock.splitCoordinates n 0).symm (k,K))) at hi
  rw [hj, hr, ha]
  change (Real.sqrt (n+1 : ℕ) : ℂ) *
      Energy.physicalSector (n+1) (Energy.Domains.conjugation (Fock.numberFormEmbedding x) (n+1))
        ((Fock.splitCoordinates n 0).symm (k,K)) = _
  rw [hi]
  dsimp only [Energy.physicalSector]
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]

theorem annihilationField_conjugation_ae (x : Fock.NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (numberConjugation x) k = Energy.Domains.conjugation (Fock.annihilationField x k) := by
  rw [annihilationField_conjugation]
  exact fockConjugationIsometry.toContinuousLinearMap.coeFn_compLp (Fock.annihilationField x)

end WeakCoupling.Symmetry
