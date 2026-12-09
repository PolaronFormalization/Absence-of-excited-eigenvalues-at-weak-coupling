module

public import WeakCoupling.PullThrough.Operator.CoreLocalTesting
public import WeakCoupling.PullThrough.Operator.CutoffGraph
public import WeakCoupling.PullThrough.Operator.HighCoreDensity

/-!
# The core identity in form coordinates

The projected core graph identity is expressed in one fixed energy space. Integrating
against arbitrary complex local L² tests gives the weak form needed for passage to the
limit.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

def coreEnergyField (p : Fock.Momentum) (m : ℕ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (u : Fock.Core.domain) :
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  restrictedHighEnergyFieldMap (-p) m K hK R hR hKR (Fock.Core.graphLift (-p) u)

theorem coreEnergyField_physical (p : Fock.Momentum) (m : ℕ) (K : Set Fock.Momentum) (hK : MeasurableSet K)
    (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (Hamiltonian.highEnergyEmbedding 0 m (coreEnergyField p m K hK R hR hKR u k) : Fock.Space)=
        Fock.annihilationField (Fock.Core.numberLift u) k := by
  have hx : Energy.graphEmbedding (-p) (Fock.Core.graphLift (-p) u) ∈ Hamiltonian.HighSectorSpace (m+1) := by
    rw [Fock.Core.graphLift_embedding]
    exact hu
  have hn : Fock.Annihilation.numberCoordinates (-p) (Fock.Core.graphLift (-p) u)=Fock.Core.numberLift u := by
    apply Fock.numberFormEmbedding_injective
    rw [Fock.Annihilation.numberCoordinates_embedding,Fock.Core.graphLift_embedding,Fock.Core.numberLift_embedding]
  have h := restrictedHighEnergyFieldMap_physical (-p) m K hK R hR hKR (Fock.Core.graphLift (-p) u) hx
  rw [hn] at h
  exact h

theorem projectedCutoffCore_fixed_form_ae (p : Fock.Momentum) (m : ℕ) (e : ℝ) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Lambda : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (u : Fock.Core.domain) (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K), ∀ w : Hamiltonian.HighEnergySpace 0 m,
      ⟪w,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
        (coreEnergyField p m K hK R hR hKR u k)⟫_ℂ=
      ⟪(Hamiltonian.highEnergyEmbedding 0 m w : Fock.Space),Fock.Commutators.projectedCutoffShiftField g (-p) (m+1) Lambda e u k⟫_ℂ := by
  filter_upwards [coreEnergyField_physical p m K hK R hR hKR u hu,
    ae_restrict_of_ae (s := K) (Fock.Commutators.projectedCutoffShiftField_graph g (-p) m Lambda e u hu)] with k hv hgraph
  obtain ⟨q,r,hq,hr,hgraph⟩ := hgraph
  have hp : -p-k=-(p+k) := by abel
  rw [hp] at hgraph
  have hvq : Hamiltonian.highEnergyEmbedding 0 m (coreEnergyField p m K hK R hR hKR u k)=q := by
    apply Subtype.ext
    exact hv.trans hq.symm
  have hpair : ∀ v : Hamiltonian.HighEnergySpace 0 m, Hamiltonian.highEnergyEmbedding 0 m v=q →
      (q,r) ∈ (LinearPMap.shift (Hamiltonian.compressed g (-(p+k)) m (some Lambda))
        ((e-1+(m : ℝ) : ℝ) : ℂ)).graph → ∀ w : Hamiltonian.HighEnergySpace 0 m,
      ⟪w,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda v⟫_ℂ=
        ⟪Hamiltonian.highEnergyEmbedding 0 m w,r⟫_ℂ := by
    have hpair := cutoffShiftGraph_fixed_pairing m e 0 (p+k)
      ((Nat.le_succ m).trans hm) he g Lambda q r
    rw [neg_zero] at hpair
    exact hpair
  intro w
  have h := hpair _ hvq hgraph w
  change ⟪w,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
    (coreEnergyField p m K hK R hR hKR u k)⟫_ℂ=
      ⟪(Hamiltonian.highEnergyEmbedding 0 m w : Fock.Space),(r : Fock.Space)⟫_ℂ at h
  rw [hr] at h
  exact h

def coreTest (m : ℕ) (w : highEnergyTestCore 0 m) : Fock.Core.domain :=
  ⟨Energy.embedding 0 (w.val : EnergySpace 0),w.property⟩

theorem projectedCutoffCore_form_test (p : Fock.Momentum) (m : ℕ) (e : ℝ) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Lambda : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (u : Fock.Core.domain) (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1))
    (w : highEnergyTestCore 0 m) (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    Integrable (fun k => (starRingEnd ℂ) (chi k)*
      ⟪w.val,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
        (coreEnergyField p m K hK R hR hKR u k)⟫_ℂ) ((volume : Measure Fock.Momentum).restrict K) ∧
    (∫ k in K, (starRingEnd ℂ) (chi k)*
      ⟪w.val,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
        (coreEnergyField p m K hK R hR hKR u k)⟫_ℂ)=
      ⟪Fock.Field.creationRestriction (localScalarTestExtension K hK chi) (Fock.Core.numberLift (coreTest m w)),
        (Fock.Commutators.coreProjectedCutoffShiftAction g (-p) (m+1) Lambda e u : Fock.Space)⟫_ℂ-
      ∫ k in K, ((starRingEnd ℂ) (chi k)*Interaction.cutoffFormFactorL2 g Lambda.val Lambda.property k)*
        ⟪(coreTest m w : Fock.Space),(u : Fock.Space)⟫_ℂ := by
  obtain ⟨hi,_,heq⟩ := projectedCutoffCore_local_test g (-p) (m+1) Lambda e u (coreTest m w) K hK chi
  have hscalar : (fun k => (starRingEnd ℂ) (chi k)*
      ⟪w.val,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
        (coreEnergyField p m K hK R hR hKR u k)⟫_ℂ) =ᵐ[(volume : Measure Fock.Momentum).restrict K]
      (fun k => (starRingEnd ℂ) (chi k)*⟪(coreTest m w : Fock.Space),
        Fock.Commutators.projectedCutoffShiftField g (-p) (m+1) Lambda e u k⟫_ℂ) := by
    filter_upwards [projectedCutoffCore_fixed_form_ae p m e hm he g Lambda K hK R hR hKR u hu] with k hk
    rw [hk w.val]
    rw [Hamiltonian.highEnergyEmbedding_apply]
    rfl
  exact ⟨hi.congr hscalar.symm,(integral_congr_ae hscalar).trans heq⟩

end WeakCoupling.PullThrough.Operator
