module

public import MathPhys
public import WeakCoupling.Fock.CutoffPairing
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Coordinate maps on bosonic sectors

The vacuum sector is identified with constants, while coordinate insertion and deletion
give measure-preserving changes of variables on higher sectors. Their L² pullbacks
provide the maps used to insert or remove a phonon momentum.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace WeakCoupling.Fock

instance zeroSectorProbability : IsProbabilityMeasure (Fock.sectorMeasure 0) where
  measure_univ := Measure.pi_empty_univ _

lemma vacuumAdapter_surjective : Function.Surjective Fock.vacuumEmbedding := by
  intro u
  refine ⟨u (fun i => Fin.elim0 i), ?_⟩
  apply Lp.ext
  apply (Fock.vacuumEmbedding_ae _).trans
  exact Filter.Eventually.of_forall (fun k => congrArg u (Subsingleton.elim _ k))

def vacuumAdapter : ℂ ≃ₗᵢ[ℂ] _root_.Fock.AmbientSector 0 :=
  LinearIsometryEquiv.ofSurjective Fock.vacuumEmbedding vacuumAdapter_surjective

def sectorInclusion (n : ℕ) : _root_.Fock.Sector (n+1) →ₗᵢ[ℂ] _root_.Fock.AmbientSector (n+1) :=
  (Fock.symmetricSector (n+1)).toSubmodule.subtypeₗᵢ

lemma permutationL2_one (n : ℕ) (u : _root_.Fock.AmbientSector n) : Fock.permutation n 1 u = u := by
  change Lp.compMeasurePreserving _ _ u = u
  have he : (Fock.permute n 1 : _root_.Fock.Configuration n → _root_.Fock.Configuration n) = id := by
    funext k i
    simp [Fock.permute_apply]
  simp only [he,Lp.compMeasurePreserving_id_apply]

lemma permutationL2_comp (n : ℕ) (τ σ : Equiv.Perm (Fin n)) (u : _root_.Fock.AmbientSector n) :
    Fock.permutation n τ (Fock.permutation n σ u) = Fock.permutation n (τ * σ) u := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : (Fock.permute n σ : _root_.Fock.Configuration n → _root_.Fock.Configuration n) ∘ Fock.permute n τ =
      Fock.permute n (τ * σ) := by
    funext k i
    simp only [Function.comp_apply,Fock.permute_apply,Equiv.Perm.mul_apply]
  simp only [he]
  rfl

set_option backward.isDefEq.respectTransparency.types false in

lemma splitCoordinates_inverse_preserving (n : ℕ) (j : Fin (n+1)) :
    MeasurePreserving (Fock.splitCoordinates n j).symm
      ((volume : Measure _root_.Fock.Momentum).prod (Fock.sectorMeasure n)) (Fock.sectorMeasure (n+1)) :=
  (Fock.splitCoordinates_preserving n j).symm _

section Pullback
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

lemma pullback_inverse (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (u : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving e he
      (Lp.compMeasurePreserving e.symm (he.symm e) u) = u := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hi : (e.symm : β → α) ∘ e = id := funext e.symm_apply_apply
  simp only [hi,Lp.compMeasurePreserving_id_apply]

def pullbackUnitary (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he)
    (fun u => ⟨Lp.compMeasurePreserving e.symm (he.symm e) u, pullback_inverse e he u⟩)

lemma pullbackUnitary_ae (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (u : Lp ℂ 2 ν) :
    pullbackUnitary e he u =ᵐ[μ] (fun x => u (e x)) :=
  Lp.coeFn_compMeasurePreserving u he
end Pullback

def splitUnitary (n : ℕ) (j : Fin (n+1)) : _root_.Fock.AmbientSector (n+1) ≃ₗᵢ[ℂ]
    Lp ℂ 2 ((volume : Measure _root_.Fock.Momentum).prod (Fock.sectorMeasure n)) :=
  pullbackUnitary (Fock.splitCoordinates n j).symm (splitCoordinates_inverse_preserving n j)

lemma splitUnitary_ae (n : ℕ) (j : Fin (n+1)) (u : _root_.Fock.AmbientSector (n+1)) :
    splitUnitary n j u =ᵐ[(volume : Measure _root_.Fock.Momentum).prod (Fock.sectorMeasure n)]
      (fun z => u ((Fock.splitCoordinates n j).symm z)) :=
  pullbackUnitary_ae _ _ _

lemma insertCoordinate_same (n : ℕ) (j : Fin (n+1)) (z : _root_.Fock.Momentum) (k : _root_.Fock.Configuration n) :
    (Fock.splitCoordinates n j).symm (z,k) j = z := by
  simp [Fock.splitCoordinates,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

lemma insertCoordinate_succAbove (n : ℕ) (j : Fin (n+1)) (z : _root_.Fock.Momentum) (k : _root_.Fock.Configuration n)
    (i : Fin n) : (Fock.splitCoordinates n j).symm (z,k) (j.succAbove i) = k i := by
  simp [Fock.splitCoordinates,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

end WeakCoupling.Fock
