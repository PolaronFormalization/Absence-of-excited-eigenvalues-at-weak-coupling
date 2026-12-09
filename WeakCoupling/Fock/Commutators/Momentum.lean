module

public import WeakCoupling.Fock.Commutators.Multipliers
public import WeakCoupling.Fock.Commutators.CoreSlices
public import WeakCoupling.Fock.Annihilation.Bounds

/-!
# Field momentum after annihilation

Momentum multiplication is defined on core vectors and has a sectorwise graph formula.
Separating one momentum coordinate gives the corresponding relation between the
annihilation field and the field-momentum operator.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreMomentumInput (a : Fin 3) (u : Fock.Core.domain) :
    (Energy.Domains.multiplier (fun n k => Fock.sectorMomentum n k a)).domain :=
  ⟨u,by
    obtain ⟨v,hv,hg⟩ := Fock.Core.momentum_component_graph a u
    exact (Energy.Domains.multiplier _).mem_domain_of_mem_graph hg⟩

def coreMomentumAction (a : Fin 3) (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨Energy.Domains.multiplier (fun n k => Fock.sectorMomentum n k a) (coreMomentumInput a u),
    Fock.Core.multiplier_mem _ u _ ((Energy.Domains.multiplier _).mem_graph (coreMomentumInput a u))⟩

theorem coreMomentumAction_graph (a : Fin 3) (u : Fock.Core.domain) :
    ((u : Fock.Space),(coreMomentumAction a u : Fock.Space)) ∈
      (Energy.Domains.multiplier (fun n k => Fock.sectorMomentum n k a)).graph :=
  (Energy.Domains.multiplier _).mem_graph (coreMomentumInput a u)

theorem annihilationField_physical_sections (x : Fock.NumberFormSpace) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Energy.physicalSector n ((Fock.annihilationField x k) n) : Fock.Configuration n → ℂ) =ᵐ[Fock.sectorMeasure n]
        (fun K => (Real.sqrt (n+1 : ℕ) : ℂ) • Fock.sectorInclusion n
          (Fock.numberFormEmbedding x (n+1)) ((Fock.splitCoordinates n 0).symm (k,K))) := by
  filter_upwards [Fock.annihilationField_representative_common_ae x] with k hk
  have hkn := hk n
  rw [Fock.Core.kernelRepresentative_physical] at hkn
  exact hkn

theorem annihilationField_momentum_sections (a : Fin 3) (u : Fock.Core.domain) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ᵐ K ∂Fock.sectorMeasure n,
      Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k) n) K =
        ((Fock.sectorMomentum n K a + k a : ℝ) : ℂ) •
          Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n) K := by
  have hg := (Energy.Domains.multiplier_graph_ae_iff _ _ _).mp (coreMomentumAction_graph a u) (n+1)
  have hp := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hg)
  have hU := annihilationField_physical_sections (Fock.Core.numberLift u) n
  have hV := annihilationField_physical_sections (Fock.Core.numberLift (coreMomentumAction a u)) n
  rw [Fock.Core.numberLift_embedding] at hU hV
  filter_upwards [hp,hU,hV] with k hk hu hv
  filter_upwards [hk,hu,hv] with K hK hu hv
  rw [hu,hv]
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
      Energy.physicalSector (n+1) ((coreMomentumAction a u : Fock.Space) (n+1))
        ((Fock.splitCoordinates n 0).symm (k,K)) = _
  rw [← hK, Fock.Annihilation.totalMomentum_insert_zero]
  simp only [PiLp.add_apply]
  have hadd : k a + Fock.sectorMomentum n K a = Fock.sectorMomentum n K a + k a := add_comm _ _
  rw [hadd]
  exact smul_comm _ _ _

/-- The unbounded momentum action is asserted on its maximal graph.
No ambient pointwise momentum operator on all Fock vectors is introduced. -/
theorem annihilationField_momentum_graph (a : Fin 3) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,
        Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k -
          (k a : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k) ∈
        (Energy.Domains.multiplier (fun n K => Fock.sectorMomentum n K a)).graph := by
  filter_upwards [ae_all_iff.mpr (annihilationField_momentum_sections a u)] with k hk
  apply (Energy.Domains.multiplier_graph_ae_iff _ _ _).mpr
  intro n
  have he : Energy.physicalSector n
      ((Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k -
        (k a : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k) n) =
      Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k) n) -
        (k a : ℂ) • Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n) := by
    change Energy.physicalSector n (_ - (k a : ℂ) • _) = _
    rw [map_sub,map_smul]
  rw [he]
  filter_upwards [hk n,
    Lp.coeFn_sub
      (Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift (coreMomentumAction a u)) k) n))
      ((k a : ℂ) • Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n)),
    Lp.coeFn_smul (k a : ℂ) (Energy.physicalSector n ((Fock.annihilationField (Fock.Core.numberLift u) k) n))]
      with K hK hsub hsmul
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
  rw [hsub,hsmul,hK,Complex.ofReal_add,add_smul,add_sub_cancel_right]

end WeakCoupling.Fock.Commutators
