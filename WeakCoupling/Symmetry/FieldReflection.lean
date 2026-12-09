module

public import WeakCoupling.Symmetry.FieldConjugation

/-!
# Field Reflection

Reflection covariance of the Bochner annihilation field, including reflection of the
external momentum variable.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem reflectedInsertion (n : ℕ) (k : Fock.Momentum) (K : Fock.Configuration n) :
    (fun i => -((Fock.splitCoordinates n 0).symm (k,K)) i) =
      (Fock.splitCoordinates n 0).symm (-k,fun i => -K i) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove (0 : Fin (n+1)) i with rfl | ⟨j,rfl⟩
  · rw [Fock.insertCoordinate_same, Fock.insertCoordinate_same]
  · rw [Fock.insertCoordinate_succAbove, Fock.insertCoordinate_succAbove]

def outerFieldReflection :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) →ₗᵢ[ℂ]
      Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun k : Fock.Momentum => -k) Analysis.Measure.space_negation_preserving

def reflectFockField :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) →L[ℂ]
      Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  (Energy.Domains.reflection.compLpL 2 volume).comp outerFieldReflection.toContinuousLinearMap

theorem reflectFockField_ae (u : Lp Fock.Space 2 (volume : Measure Fock.Momentum)) :
    reflectFockField u =ᵐ[volume] (fun k => Energy.Domains.reflection (u (-k))) := by
  have ho : outerFieldReflection u =ᵐ[volume] (fun k => u (-k)) :=
    Lp.coeFn_compMeasurePreserving u Analysis.Measure.space_negation_preserving
  filter_upwards [ho, Energy.Domains.reflection.coeFn_compLp (outerFieldReflection u)] with k ho hi
  have he : reflectFockField u k = Energy.Domains.reflection (outerFieldReflection u k) := hi
  rw [he, ho]

theorem annihilationField_reflection (x : Fock.NumberFormSpace) :
    Fock.annihilationField (numberReflection x) = reflectFockField (Fock.annihilationField x) := by
  have hj := Fock.annihilationField_representative_common_ae (numberReflection x)
  rw [numberReflection_intertwines] at hj
  have ha := Analysis.Measure.space_negation_preserving.quasiMeasurePreserving.ae
    (Fock.annihilationField_representative_common_ae x)
  have hi (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae
      (Energy.Domains.reflection_physical (Fock.numberFormEmbedding x) (n+1)))
  apply Lp.ext
  filter_upwards [hj, ha, ae_all_iff.mpr hi, reflectFockField_ae (Fock.annihilationField x)]
    with k hj ha hi hfield
  rw [hfield]
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have hjn := hj n
  have han := ha n
  rw [Fock.Core.kernelRepresentative_physical] at hjn han
  have hneg := (Energy.Domains.configurationNegation_preserving n).quasiMeasurePreserving.ae han
  filter_upwards [hjn, hneg, hi n, Energy.Domains.reflection_physical (Fock.annihilationField x (-k)) n]
    with K hj ha hi hr
  change Energy.physicalSector n (Fock.annihilationField x (-k) n) (fun i => -K i) =
    (Real.sqrt (n+1 : ℕ) : ℂ) • Fock.sectorInclusion n (Fock.numberFormEmbedding x (n+1))
      ((Fock.splitCoordinates n 0).symm (-k,fun i => -K i)) at ha
  change Energy.physicalSector (n+1) (Energy.Domains.reflection (Fock.numberFormEmbedding x) (n+1))
      ((Fock.splitCoordinates n 0).symm (k,K)) =
    Energy.physicalSector (n+1) (Fock.numberFormEmbedding x (n+1))
      (fun i => -((Fock.splitCoordinates n 0).symm (k,K)) i) at hi
  rw [hj, hr, ha]
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
      Energy.physicalSector (n+1) (Energy.Domains.reflection (Fock.numberFormEmbedding x) (n+1))
        ((Fock.splitCoordinates n 0).symm (k,K)) = _
  rw [hi, reflectedInsertion]
  rfl

theorem annihilationField_reflection_ae (x : Fock.NumberFormSpace) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (numberReflection x) k = Energy.Domains.reflection (Fock.annihilationField x (-k)) := by
  rw [annihilationField_reflection]
  exact reflectFockField_ae (Fock.annihilationField x)

end WeakCoupling.Symmetry
