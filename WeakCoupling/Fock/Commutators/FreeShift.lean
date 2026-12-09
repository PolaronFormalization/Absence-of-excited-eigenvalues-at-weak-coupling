module

public import WeakCoupling.Fock.Commutators.CutoffAction
public import WeakCoupling.Fock.Commutators.Momentum

/-!
# Pulling annihilation through the free Hamiltonian

Separating one phonon changes the free symbol by the remaining momentum and particle-
number shift. The section formula gives a Bochner field whose almost-everywhere graph is
that of the shifted free fiber operator.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreFreeActionCore (P : Fock.Momentum) (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨coreFreeAction P u,Fock.Core.freeOperator_mem P (coreFreeInput P u) u.property⟩

theorem freeSymbol_insert_zero (P k : Fock.Momentum) (n : ℕ) (K : Fock.Configuration n) :
    Froehlich.Fiber.freeSymbol P (n+1) ((Fock.splitCoordinates n 0).symm (k,K)) =
      Froehlich.Fiber.freeSymbol (P-k) n K + 1 := by
  calc
    _ = Froehlich.Fiber.energyWeight (P-k) n K ^ 2 := (Fock.Annihilation.movingEnergyWeight_exact P k n K).symm
    _ = 1 + Froehlich.Fiber.freeSymbol (P-k) n K := Froehlich.Fiber.energyWeight_sq (P-k) n K
    _ = _ := add_comm _ _

theorem annihilationField_free_sections (P : Fock.Momentum) (u : Fock.Core.domain) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ᵐ K ∂Fock.sectorMeasure n,
      Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k) n) K =
        ((Froehlich.Fiber.freeSymbol (P-k) n K + 1 : ℝ) : ℂ) •
          Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n) K := by
  have hgraph : ((u : Fock.Space),(coreFreeActionCore P u : Fock.Space)) ∈
      (Energy.freeOperator P).graph := (Energy.freeOperator P).mem_graph (coreFreeInput P u)
  have hg := (Energy.Domains.freeOperator_graph_ae_iff P _ _).mp hgraph (n+1)
  have hp := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hg)
  have hU := annihilationField_physical_sections (Fock.Core.numberLift u) n
  have hV := annihilationField_physical_sections (Fock.Core.numberLift (coreFreeActionCore P u)) n
  rw [Fock.Core.numberLift_embedding] at hU hV
  filter_upwards [hp,hU,hV] with k hk hu hv
  filter_upwards [hk,hu,hv] with K hK hu hv
  rw [hu,hv]
  change (Real.sqrt (n+1 : ℕ) : ℂ) • Energy.physicalSector (n+1)
    ((coreFreeActionCore P u : Fock.Space) (n+1))
      ((Fock.splitCoordinates n 0).symm (k,K)) = _
  rw [← hK,freeSymbol_insert_zero]
  exact smul_comm _ _ _

/-- The moving free multiplier acts on almost every annihilation
slice, and its value is the difference of two canonical L² fields. -/
theorem annihilationField_free_graph (P : Fock.Momentum) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,
        Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k -
          Fock.annihilationField (Fock.Core.numberLift u) k) ∈ (Energy.freeOperator (P-k)).graph := by
  filter_upwards [ae_all_iff.mpr (annihilationField_free_sections P u)] with k hk
  apply (Energy.Domains.freeOperator_graph_ae_iff (P-k) _ _).mpr
  intro n
  have he : Energy.physicalSector n
      ((Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k -
        Fock.annihilationField (Fock.Core.numberLift u) k) n) =
      Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k) n) -
        Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n) := by
    change Energy.physicalSector n (_ - _) = _
    exact map_sub _ _ _
  rw [he]
  filter_upwards [hk n,Lp.coeFn_sub
    (Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k) n))
    (Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n))] with K hK hsub
  simp only [Pi.sub_apply] at hsub
  rw [hsub,hK,Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul,add_sub_cancel_right]

def freeShiftField (P : Fock.Momentum) (u : Fock.Core.domain) :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) - Fock.annihilationField (Fock.Core.numberLift u)

theorem freeShiftField_graph (P : Fock.Momentum) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,freeShiftField P u k) ∈ (Energy.freeOperator (P-k)).graph := by
  filter_upwards [annihilationField_free_graph P u,
    Lp.coeFn_sub (Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)))
      (Fock.annihilationField (Fock.Core.numberLift u))] with k hk hsub
  have he : freeShiftField P u k = Fock.annihilationField (Fock.Core.numberLift (coreFreeActionCore P u)) k -
      Fock.annihilationField (Fock.Core.numberLift u) k := hsub
  rwa [he]

end WeakCoupling.Fock.Commutators
