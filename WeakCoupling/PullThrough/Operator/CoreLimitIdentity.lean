module

public import WeakCoupling.PullThrough.Operator.CoreFormTesting
public import WeakCoupling.PullThrough.Operator.CoreLimit
public import WeakCoupling.PullThrough.Operator.HighGraphCore

/-!
# Extending the tested core identity

The complex tested core identity extends to the full free operator domain by graph-norm
approximation. Bounded local fields and shifted Hamiltonian outputs determine the
limiting identity.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.PullThrough.Operator
 theorem cutoff_freeGraph_test_identity (p : Fock.Momentum) (m : ℕ) (e : ℝ) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (Lambda : Analysis.PositiveCutoff)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (hT : AEStronglyMeasurable
      (fun k : Fock.Momentum => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda :
        Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) ((volume : Measure Fock.Momentum).restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda‖ ≤ M)
    (x : Energy.GraphSpace (-p)) (hx : Energy.graphEmbedding (-p) x ∈ Hamiltonian.HighSectorSpace (m+1))
    (w : highEnergyTestCore 0 m) (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    localL2TestFunctional K chi w.val
      (Analysis.Fields.operatorFieldValue K hK
        (fun k : Fock.Momentum => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda :
          Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) hT M hM
        (restrictedHighEnergyFieldMap (-p) m K hK R hR hKR x))=
      cutoffGraphTestRHS g (-p) (m+1) Lambda e K hK chi (coreTest m w) x := by
  let T : Fock.Momentum → Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m :=
    fun k => Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
  let A : Energy.GraphSpace (-p) →L[ℂ] ℂ := (localL2TestFunctional K chi w.val).comp
    ((Analysis.Fields.operatorFieldAction K hK T hT M hM).comp (restrictedHighEnergyFieldMap (-p) m K hK R hR hKR))
  let B := cutoffGraphTestRHS g (-p) (m+1) Lambda e K hK chi (coreTest m w)
  obtain ⟨xs,hcore,hxs⟩ := highFreeGraph_core_approximation (-p) (m+1) x hx
  let us : ℕ → Fock.Core.domain := fun j => ⟨Energy.graphEmbedding (-p) (xs j),(hcore j).1⟩
  have hsame (j : ℕ) : Fock.Core.graphLift (-p) (us j)=xs j := by
    apply Energy.graphEmbedding_injective (-p)
    rw [Fock.Core.graphLift_embedding]
  have hus (j : ℕ) : (us j : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1) := (hcore j).2
  have htest (j : ℕ) : A (xs j)=B (xs j) := by
    rw [←hsame j]
    have hAE := Analysis.Fields.operatorFieldValue_ae K hK T hT M hM
      (restrictedHighEnergyFieldMap (-p) m K hK R hR hKR (Fock.Core.graphLift (-p) (us j)))
    have hcalc : A (Fock.Core.graphLift (-p) (us j))=
        ∫ k in K, (starRingEnd ℂ) (chi k)*
          ⟪w.val,Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Lambda
            (coreEnergyField p m K hK R hR hKR (us j) k)⟫_ℂ := by
      change localL2TestFunctional K chi w.val
        (Analysis.Fields.operatorFieldValue K hK T hT M hM
          (restrictedHighEnergyFieldMap (-p) m K hK R hR hKR (Fock.Core.graphLift (-p) (us j))))=_
      rw [localL2TestFunctional_integral]
      apply integral_congr_ae
      filter_upwards [hAE] with k hk
      rw [hk]
      rfl
    have hEq := (projectedCutoffCore_form_test p m e hm he g Lambda K hK R hR hKR (us j) (hus j) w chi).2
    rw [hcalc,hEq]
    exact (cutoffGraphTestRHS_core g (-p) (m+1) Lambda e K hK chi (coreTest m w) (us j)).symm
  have hA : Tendsto (fun j => A (xs j)) atTop (𝓝 (A x)) := (A.continuous.tendsto x).comp hxs
  have hB : Tendsto (fun j => B (xs j)) atTop (𝓝 (B x)) := (B.continuous.tendsto x).comp hxs
  have heq : (fun j => A (xs j))=(fun j => B (xs j)) := funext htest
  rw [heq] at hA
  exact tendsto_nhds_unique hA hB

end WeakCoupling.PullThrough.Operator
