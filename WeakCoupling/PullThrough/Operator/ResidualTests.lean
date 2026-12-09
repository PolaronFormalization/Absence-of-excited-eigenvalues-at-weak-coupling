module

public import WeakCoupling.PullThrough.Operator.ResidualSourcePairing
public import WeakCoupling.PullThrough.Operator.CoreLimitIdentity
public import WeakCoupling.Analysis.Fields.WeakEquations

/-!
# Vanishing of the cutoff residual

The cutoff energy residual vanishes against all scalar and energy-space tests. The
tested free-graph identity and the square-root-number source pairing give the required
equations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R)
    (hKR : ∀ k ∈ K, ‖k‖ ≤ R)
    (hT : AEStronglyMeasurable
      (fun k : Fock.Momentum => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ :
        Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) ((volume : Measure Fock.Momentum).restrict K))
    (M : ℝ) (hM : ∀ k ∈ K, ‖Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ‖ ≤ M)
    (F : Fock.NumberFormSpace) (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1))

theorem cutoffEnergyResidual_test_zero (w : highEnergyTestCore 0 m)
    (chi : Lp ℂ 2 ((volume : Measure Fock.Momentum).restrict K)) :
    localL2TestFunctional K chi w.val
      (cutoffEnergyResidual m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF) = 0 := by
  let x := cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩
  have hx : Energy.graphEmbedding (-p) x ∈ Hamiltonian.HighSectorSpace (m+1) := by
    rw [cutoffAuxiliaryGraphCoordinate_physical]
    exact (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩).property
  let B : Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
    Analysis.Fields.operatorFieldValue (V := Hamiltonian.HighEnergySpace 0 m) (W := Hamiltonian.HighEnergySpace 0 m) K hK
      (fun k => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ :
        Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) hT M hM
      (cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR ⟨Fock.numberFormEmbedding F,hF⟩)
  let D := cutoffLocalDualSource m e p he Λ g hg hs K F hF
  have hleft : localL2TestFunctional K chi w.val B =
      cutoffGraphTestRHS g (-p) (m+1) Λ e K hK chi (coreTest m w) x :=
    cutoff_freeGraph_test_identity p m e hm he g Λ K hK R hR hKR hT M hM x hx w chi
  have hright : localL2TestFunctional K chi w.val D =
      cutoffGraphTestRHS g (-p) (m+1) Λ e K hK chi (coreTest m w) x :=
    cutoffLocalDualSource_test m e p hm he Λ g hg hs K hK F hF w chi
  change localL2TestFunctional K chi w.val (B-D) = 0
  rw [map_sub,hleft,hright,sub_self]

theorem cutoffEnergyResidual_zero :
    cutoffEnergyResidual m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF = 0 := by
  apply Analysis.Fields.residual_zero_of_dense_scalar_tests ((volume : Measure Fock.Momentum).restrict K) _
    (highEnergyTestCore 0 m) (highEnergyTestCore_dense 0 m)
  intro w hw chi
  have h := cutoffEnergyResidual_test_zero m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF ⟨w,hw⟩ chi
  rw [localL2TestFunctional_integral] at h
  exact h

include hT M hM in
theorem cutoffEnergyResidual_weak_ae :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ :
        Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)
        (cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR ⟨Fock.numberFormEmbedding F,hF⟩ k) =
        cutoffLocalDualSource m e p he Λ g hg hs K F hF k := by
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp
    (cutoffEnergyResidual_zero m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF)
  filter_upwards [cutoffEnergyResidual_ae m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF,hz]
    with k hval hzero
  have heq := hval.symm.trans hzero
  exact sub_eq_zero.mp heq

end WeakCoupling.PullThrough.Operator
