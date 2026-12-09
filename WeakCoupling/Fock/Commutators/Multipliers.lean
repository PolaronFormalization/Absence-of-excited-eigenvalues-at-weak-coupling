module

public import WeakCoupling.Fock.Commutators.CCR
public import WeakCoupling.Fock.Core.Polynomials

/-!
# The number-operator pull-through identity

Core vectors lie in the number-power domains needed to commute annihilation with
particle number. Sectorwise multiplication gives the number pull-through formula and the
almost-everywhere number-operator graph of the annihilation sections.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreNumberInput (u : Fock.Core.domain) : Fock.number.domain :=
  ⟨u,Fock.Core.mem_number_domain u.property⟩

def coreNumberAction (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨Fock.number (coreNumberInput u),Fock.Core.number_mem _ u.property⟩

theorem coreNumberAction_apply (u : Fock.Core.domain) (n : ℕ) :
    (coreNumberAction u : Fock.Space) n = (n : ℂ) • (u : Fock.Space) n :=
  Analysis.HilbertSum.numberDiagonal_apply Fock.Sector (coreNumberInput u) n

/-- Retained number pullthrough is available on each core input. -/
def coreThreeHalfInput (u : Fock.Core.domain) :
    (Analysis.HilbertSum.shiftedNumberPower Fock.Sector (3/2)).domain :=
  ⟨u,Analysis.HilbertSum.finiteSectorDomain_le Fock.Sector (fun n => ((n : ℝ)+1)^(3/2 : ℝ))
    (Fock.Core.domain_le_finiteSector u.property)⟩

theorem core_number_pullthrough (f : Fock.OneParticleSpace) (u : Fock.Core.domain) :
    Fock.smearedAnnihilation f (Fock.pullthroughAnnihilationNumberInput f (coreThreeHalfInput u)) =
      Fock.number (Fock.pullthroughShiftedNumberInput
        (Fock.pullthroughAnnihilationOutput f (coreThreeHalfInput u))) +
        (Fock.pullthroughAnnihilationOutput f (coreThreeHalfInput u)).val :=
  Fock.ordinary_annihilation_number_pullthrough_plus f (coreThreeHalfInput u)

theorem annihilationField_number_components (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ n,
      (Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)) k) n =
        ((n+1 : ℕ) : ℂ) • (Fock.annihilationField (Fock.Core.numberLift u) k) n := by
  have hlinear (n : ℕ) :
      Fock.Currying.curry n ((coreNumberAction u : Fock.Space) (n+1)) =
        ((n+1 : ℕ) : ℂ) • Fock.Currying.curry n ((u : Fock.Space) (n+1)) := by
    rw [coreNumberAction_apply, map_smul]
  have hcoe (n : ℕ) := Lp.coeFn_smul ((n+1 : ℕ) : ℂ)
    (Fock.Currying.curry n ((u : Fock.Space) (n+1)))
  have hN := Fock.annihilationField_scaled_common_ae (Fock.Core.numberLift (coreNumberAction u))
  have hU := Fock.annihilationField_scaled_common_ae (Fock.Core.numberLift u)
  rw [Fock.Core.numberLift_embedding] at hN hU
  filter_upwards [hN,hU,ae_all_iff.mpr hcoe] with k hkN hkU hkcoe
  intro n
  rw [hkN n,hkU n,hlinear n,hkcoe n]
  simp only [Pi.smul_apply]
  exact smul_comm _ _ _

/-- A N u = (N+1) A u, expressed as membership in the 
number graph; the vector-valued difference is itself an L² field. -/
theorem annihilationField_number_graph (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,
        Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)) k -
          Fock.annihilationField (Fock.Core.numberLift u) k) ∈ Fock.number.graph := by
  filter_upwards [annihilationField_number_components u] with k hk
  apply (Analysis.HilbertSum.scalarDiagonal_graph_iff Fock.Sector (fun n => (n : ℝ)) _).mpr
  intro n
  change (Fock.annihilationField (Fock.Core.numberLift (coreNumberAction u)) k) n -
      (Fock.annihilationField (Fock.Core.numberLift u) k) n = (n : ℂ) • (Fock.annihilationField (Fock.Core.numberLift u) k) n
  rw [hk n]
  simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_right]

end WeakCoupling.Fock.Commutators
