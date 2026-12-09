module

public import WeakCoupling.Fock.Annihilation.Operator
public import WeakCoupling.Hamiltonian.Sectors

/-!
# Energy-valued annihilation fields

The annihilation field of a free-graph vector takes values in one fixed high-sector
energy space. This supplies the energy-valued term in the cutoff residual.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

theorem annihilationField_mem_high_of_number_high (m : ℕ) (x : Fock.NumberFormSpace)
    (hx : Fock.numberFormEmbedding x ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), Fock.annihilationField x k ∈ Hamiltonian.HighSectorSpace m := by
  have hfix : Fock.numberFormHighProjection (m+1) x = x := by
    apply Fock.numberFormEmbedding_injective
    rw [Fock.numberFormEmbedding_highProjection]
    exact (Hamiltonian.highSector_mem_iff (m+1) _).mp hx
  have h := Fock.annihilationField_highProjection_ae m x
  rw [hfix] at h
  filter_upwards [h] with k hk
  exact (Hamiltonian.highSector_mem_iff m _).mpr hk.symm

variable (P : Fock.Momentum) (m : ℕ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

def restrictedHighEnergyFieldMap : Energy.GraphSpace P →L[ℂ]
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  ((Hamiltonian.highEnergyProject 0 m).compLpL 2 ((volume : Measure Fock.Momentum).restrict K)).comp
    (Fock.Annihilation.restrictedEnergyFieldMap P K hK R hR hKR)

theorem restrictedHighEnergyFieldMap_physical (x : Energy.GraphSpace P)
    (hx : Energy.graphEmbedding P x ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (Hamiltonian.highEnergyEmbedding 0 m (restrictedHighEnergyFieldMap P m K hK R hR hKR x k) : Fock.Space) =
        Fock.annihilationField (Fock.Annihilation.numberCoordinates P x) k := by
  have hnum : Fock.numberFormEmbedding (Fock.Annihilation.numberCoordinates P x) ∈ Hamiltonian.HighSectorSpace (m+1) := by
    rw [Fock.Annihilation.numberCoordinates_embedding]
    exact hx
  have hhigh := ae_restrict_of_ae (s := K)
    (annihilationField_mem_high_of_number_high m (Fock.Annihilation.numberCoordinates P x) hnum)
  have hmap := (Hamiltonian.highEnergyProject 0 m).coeFn_compLp (Fock.Annihilation.restrictedEnergyFieldMap P K hK R hR hKR x)
  filter_upwards [hmap,Fock.Annihilation.restrictedEnergyFieldMap_physical P K hK R hR hKR x,hhigh] with k hk hp hh
  change (Hamiltonian.highEnergyEmbedding 0 m
    ((Hamiltonian.highEnergyProject 0 m).compLp (Fock.Annihilation.restrictedEnergyFieldMap P K hK R hR hKR x) k) : Fock.Space) = _
  rw [hk]
  change Energy.embedding 0 (Energy.highProjection 0 m
    (Fock.Annihilation.restrictedEnergyFieldMap P K hK R hR hKR x k)) = _
  rw [Energy.highProjection_intertwines,hp]
  exact (Hamiltonian.highSector_mem_iff m _).mp hh

end WeakCoupling.PullThrough.Operator
