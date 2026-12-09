module

public import WeakCoupling.PullThrough.Operator.CutoffGraph
public import WeakCoupling.PullThrough.Operator.SourceField
public import WeakCoupling.Analysis.Fields.Operators
public import WeakCoupling.Fock.Commutators.ProjectedCore

/-!
# The localized energy residual

The compressed shifted cutoff form defines an energy-valued residual on local momentum
sets. Measurability and norm bounds of the form family make this residual an L² field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def cutoffVector (f : Hamiltonian.HighSectorSpace (m+1)) : Hamiltonian.HighSectorSpace m :=
  ⟨(Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs f : Fock.Space),
    Fock.Commutators.highSector_mem_of_succ m _ (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs f).property⟩

variable (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R)
    (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

def cutoffLocalDualSource (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  localDualSource m K F
    (cutoffVector m e p he Λ g hg hs ⟨Fock.numberFormEmbedding F,hF⟩)
    (fun k => Interaction.cutoffFormFactorL2 g Λ.val Λ.property k)
    ((Lp.memLp (Interaction.cutoffFormFactorL2 g Λ.val Λ.property)).restrict K)

variable (hT : AEStronglyMeasurable
    (fun k : Fock.Momentum => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ : Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m))
    ((volume : Measure Fock.Momentum).restrict K)) (M : ℝ)
    (hM : ∀ k ∈ K, ‖Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ‖ ≤ M)

def cutoffEnergyResidual (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  Analysis.Fields.operatorFieldValue (V := Hamiltonian.HighEnergySpace 0 m) (W := Hamiltonian.HighEnergySpace 0 m) K hK
    (fun k => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ : Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) hT M hM
    (cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR ⟨Fock.numberFormEmbedding F,hF⟩) -
      cutoffLocalDualSource m e p he Λ g hg hs K F hF

theorem cutoffEnergyResidual_ae (F : Fock.NumberFormSpace)
    (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      cutoffEnergyResidual m e p hm he Λ g hg hs K hK R hR hKR hT M hM F hF k =
        @Sub.sub (Hamiltonian.HighEnergySpace 0 m) inferInstance
          ((Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ :
            Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)
            (cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR ⟨Fock.numberFormEmbedding F,hF⟩ k))
          (cutoffLocalDualSource m e p he Λ g hg hs K F hF k) := by
  let U := cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR ⟨Fock.numberFormEmbedding F,hF⟩
  let B := Analysis.Fields.operatorFieldValue (V := Hamiltonian.HighEnergySpace 0 m) (W := Hamiltonian.HighEnergySpace 0 m) K hK
    (fun k => (Cutoff.Convergence.formOperator m e 0 (p+k) ((Nat.le_succ m).trans hm) he g Λ : Hamiltonian.HighEnergySpace 0 m →L[ℂ] Hamiltonian.HighEnergySpace 0 m)) hT M hM U
  let D := cutoffLocalDualSource m e p he Λ g hg hs K F hF
  filter_upwards [Lp.coeFn_sub B D,Analysis.Fields.operatorFieldValue_ae (V := Hamiltonian.HighEnergySpace 0 m) (W := Hamiltonian.HighEnergySpace 0 m) K hK _ hT M hM U] with k hsub hval
  simp only [Pi.sub_apply] at hsub
  change (B-D) k = _
  rw [hsub,hval]
  rfl

end WeakCoupling.PullThrough.Operator
