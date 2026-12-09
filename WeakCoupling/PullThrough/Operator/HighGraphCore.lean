module

public import WeakCoupling.Fock.Core.Lifts
public import WeakCoupling.Hamiltonian.Sectors
public import Mathlib.Topology.Sequences

/-!
# Graph approximation preserving high sectors

Vectors in a high-sector free operator domain admit bounded-momentum core approximations
in the free graph norm. The approximations preserve the prescribed particle-number
restriction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.PullThrough.Operator

def graphHighProjection (P : Fock.Momentum) (m : ℕ) : Energy.GraphSpace P →L[ℂ] Energy.GraphSpace P :=
  (Energy.graphCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Fock.highSectorProjection m).comp (Energy.graphCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem graphHighProjection_physical (P : Fock.Momentum) (m : ℕ) (x : Energy.GraphSpace P) :
    Energy.graphEmbedding P (graphHighProjection P m x) = Fock.highSectorProjection m (Energy.graphEmbedding P x) := by
  apply lp.ext
  funext n
  change Energy.sectorGraphEmbedding P n (Fock.highSectorProjection m (Energy.graphCoordinates P x) n) =
    Fock.highSectorProjection m (Energy.graphEmbedding P x) n
  rw [Fock.highSectorProjection_apply,Fock.highSectorProjection_apply]
  split_ifs
  · rfl
  · exact map_zero _

theorem highFreeGraph_core_approximation (P : Fock.Momentum) (m : ℕ) (x : Energy.GraphSpace P)
    (hx : Energy.graphEmbedding P x ∈ Hamiltonian.HighSectorSpace m) :
    ∃ xs : ℕ → Energy.GraphSpace P,
      (∀ j, Energy.graphEmbedding P (xs j) ∈ Fock.Core.domain ∧
        Energy.graphEmbedding P (xs j) ∈ Hamiltonian.HighSectorSpace m) ∧ Tendsto xs atTop (𝓝 x) := by
  have hfix : graphHighProjection P m x = x := by
    apply Energy.graphEmbedding_injective P
    rw [graphHighProjection_physical]
    exact (Hamiltonian.highSector_mem_iff m _).mp hx
  have hc := mem_closure_image (graphHighProjection P m).continuous.continuousAt (Fock.Core.freeOperatorCore_dense P x)
  rw [hfix] at hc
  let S : Set (Energy.GraphSpace P) := {y |
    Energy.graphEmbedding P y ∈ Fock.Core.domain ∧ Energy.graphEmbedding P y ∈ Hamiltonian.HighSectorSpace m}
  change ∃ xs : ℕ → Energy.GraphSpace P, (∀ j, xs j ∈ S) ∧ Tendsto xs atTop (𝓝 x)
  apply (mem_closure_iff_seq_limit (s := S) (a := x)).mp
  apply (closure_mono (t := S) ?_) hc
  rintro _ ⟨z,hz,rfl⟩
  constructor
  · rw [graphHighProjection_physical]
    exact Fock.Core.highSectorProjection_mem m ⟨Energy.graphEmbedding P z,hz⟩
  · apply (Hamiltonian.highSector_mem_iff m _).mpr
    rw [graphHighProjection_physical]
    exact congrArg (fun T : Fock.Space →L[ℂ] Fock.Space => T (Energy.graphEmbedding P z))
      (Fock.highSectorProjection_idempotent m)

end WeakCoupling.PullThrough.Operator
