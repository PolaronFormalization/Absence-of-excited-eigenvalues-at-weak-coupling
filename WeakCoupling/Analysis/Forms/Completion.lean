module

public import MathPhys
public import MathPhys.Analysis.Forms.Riesz
public import WeakCoupling.Analysis.Forms.CrossBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Tactic
public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completion of an operator domain in the form norm

The domain of the operator associated with a coercive form is dense for the form norm.
Completing that domain recovers the form Hilbert space, with compatible embeddings into
the physical Hilbert space.
-/

@[expose] public section
noncomputable section
open scoped Topology InnerProductSpace
namespace WeakCoupling.Analysis

section Completion
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def completionTransport (i : E →ₗᵢ[ℂ] F) : UniformSpace.Completion E →L[ℂ] F :=
  i.toContinuousLinearMap.fromCompletion

lemma completionTransport_coe (i : E →ₗᵢ[ℂ] F) (u : E) : completionTransport i u = i u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

lemma completionTransport_norm (i : E →ₗᵢ[ℂ] F) (u : UniformSpace.Completion E) :
    ‖completionTransport i u‖ = ‖u‖ := by
  refine UniformSpace.Completion.induction_on (p := fun x => ‖completionTransport i x‖ = ‖x‖) u ?_ ?_
  · exact isClosed_eq ((completionTransport i).continuous.norm) continuous_norm
  · intro x
    rw [completionTransport_coe,UniformSpace.Completion.norm_coe,i.norm_map]

def completionTransportIsometry (i : E →ₗᵢ[ℂ] F) : UniformSpace.Completion E →ₗᵢ[ℂ] F where
  toLinearMap := (completionTransport i).toLinearMap
  norm_map' := completionTransport_norm i

lemma completionTransport_surjective (i : E →ₗᵢ[ℂ] F) (hi : DenseRange i) :
    Function.Surjective (completionTransportIsometry i) := by
  have hc : IsClosed (Set.range (completionTransportIsometry i)) :=
    (completionTransportIsometry i).isometry.isClosedEmbedding.isClosed_range
  intro y
  apply closure_minimal (s := Set.range i) (t := Set.range (completionTransportIsometry i)) ?_ hc (hi y)
  rintro _ ⟨x,rfl⟩
  exact ⟨(x : UniformSpace.Completion E),completionTransport_coe i x⟩

def completionTransportEquiv (i : E →ₗᵢ[ℂ] F) (hi : DenseRange i) : UniformSpace.Completion E ≃ₗᵢ[ℂ] F :=
  LinearIsometryEquiv.ofSurjective (completionTransportIsometry i) (completionTransport_surjective i hi)

lemma completionTransportEquiv_coe (i : E →ₗᵢ[ℂ] F) (hi : DenseRange i) (x : E) :
    completionTransportEquiv i hi x = i x := completionTransport_coe i x
end Completion

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def _root_.WeakCoupling.Analysis.embeddingForm (J : Q →L[ℂ] H) : _root_.MathPhys.Form Q :=
  ((innerₛₗ ℂ).comp J.toLinearMap).compl₂ J.toLinearMap

lemma _root_.WeakCoupling.Analysis.embeddingForm_apply (J : Q →L[ℂ] H) (u v : Q) :
    _root_.WeakCoupling.Analysis.embeddingForm J u v = ⟪J u,J v⟫_ℂ := rfl

def _root_.WeakCoupling.Analysis.shiftedForm (q : _root_.MathPhys.Form Q) (J : Q →L[ℂ] H) (c : ℝ) : _root_.MathPhys.Form Q :=
  q+(c : ℂ) • _root_.WeakCoupling.Analysis.embeddingForm J

lemma _root_.WeakCoupling.Analysis.shiftedForm_apply (q : _root_.MathPhys.Form Q) (J : Q →L[ℂ] H) (c : ℝ) (u v : Q) :
    _root_.WeakCoupling.Analysis.shiftedForm q J c u v = q u v+(c : ℂ)*⟪J u,J v⟫_ℂ := by
  simp only [_root_.WeakCoupling.Analysis.shiftedForm,LinearMap.add_apply,LinearMap.smul_apply,_root_.WeakCoupling.Analysis.embeddingForm_apply,smul_eq_mul]

lemma _root_.WeakCoupling.Analysis.shiftedForm_hermitian (q : _root_.MathPhys.Form Q) (J : Q →L[ℂ] H) (c : ℝ)
    (hs : ∀ u v, q u v = star (q v u)) :
    ∀ u v, _root_.WeakCoupling.Analysis.shiftedForm q J c u v = star (_root_.WeakCoupling.Analysis.shiftedForm q J c v u) := by
  intro u v
  simp only [_root_.WeakCoupling.Analysis.shiftedForm_apply,star_add,star_mul,Complex.star_def,Complex.conj_ofReal,
    inner_conj_symm,← hs u v,mul_comm]

variable (d : _root_.MathPhys.CoerciveForm Q H)

def energyForm : _root_.MathPhys.Form Q := _root_.WeakCoupling.Analysis.shiftedForm d.form d.embedding d.shift

lemma energyForm_apply (u v : Q) : energyForm d u v = d.form u v+(d.shift : ℂ)*⟪d.embedding u,d.embedding v⟫_ℂ :=
  _root_.WeakCoupling.Analysis.shiftedForm_apply _ _ _ _ _

lemma energyForm_diagonal_re (u : Q) : (energyForm d u u).re =
    (d.form u u).re+d.shift*‖d.embedding u‖ ^ 2 := by
  have hi : (⟪d.embedding u,d.embedding u⟫_ℂ).re = ‖d.embedding u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (d.embedding u)).symm
  simp only [energyForm_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hi]

lemma energyForm_lower (u : Q) : d.lower*‖u‖ ^ 2 ≤ (energyForm d u u).re := by
  rw [energyForm_diagonal_re]
  exact d.lower_bound u

lemma energyForm_upper (u : Q) : (energyForm d u u).re ≤ d.upper*‖u‖ ^ 2 := by
  rw [energyForm_diagonal_re]
  exact d.upper_bound u

variable [CompleteSpace Q]

variable [CompleteSpace H]

instance energyInnerProductSpace : InnerProductSpace ℂ (MathPhys.CoerciveForm.EnergySpace d) := by
  letI : InnerProductSpace.Core ℂ (MathPhys.CoerciveForm.EnergySpace d) := MathPhys.CoerciveForm.energyCore d
  exact InnerProductSpace.ofCore (MathPhys.CoerciveForm.energyCore d).toCore

omit [CompleteSpace Q] [CompleteSpace H] in
lemma energy_inner (u v : MathPhys.CoerciveForm.EnergySpace d) : ⟪u,v⟫_ℂ =
    energyForm d (MathPhys.CoerciveForm.energyCoordinates d u) (MathPhys.CoerciveForm.energyCoordinates d v) := rfl

omit [CompleteSpace Q] [CompleteSpace H] in
lemma energy_norm_sq (u : MathPhys.CoerciveForm.EnergySpace d) : ‖u‖ ^ 2 =
    (energyForm d (MathPhys.CoerciveForm.energyCoordinates d u) (MathPhys.CoerciveForm.energyCoordinates d u)).re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) u

omit [CompleteSpace Q] [CompleteSpace H] in
lemma energy_norm_sq_bounds (u : MathPhys.CoerciveForm.EnergySpace d) :
    d.lower*‖MathPhys.CoerciveForm.energyCoordinates d u‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ d.upper*‖MathPhys.CoerciveForm.energyCoordinates d u‖ ^ 2 := by
  rw [energy_norm_sq]
  exact ⟨energyForm_lower d _,energyForm_upper d _⟩

omit [CompleteSpace Q] [CompleteSpace H] in
lemma energy_original_bound (u : MathPhys.CoerciveForm.EnergySpace d) :
    ‖MathPhys.CoerciveForm.energyCoordinates d u‖ ≤ (Real.sqrt d.lower)⁻¹*‖u‖ := by
  have hs := Real.sq_sqrt d.lower_pos.le
  have hp := Real.sqrt_pos.mpr d.lower_pos
  have hl := (energy_norm_sq_bounds d u).1
  have he : Real.sqrt d.lower * ‖MathPhys.CoerciveForm.energyCoordinates d u‖ ≤ ‖u‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg u)
    simpa only [← sq,mul_pow,Real.sq_sqrt d.lower_pos.le] using hl
  calc
    _ = (Real.sqrt d.lower)⁻¹*(Real.sqrt d.lower*‖MathPhys.CoerciveForm.energyCoordinates d u‖) := by field_simp [ne_of_gt hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hp.le)

omit [CompleteSpace Q] [CompleteSpace H] in
def energyEquiv : MathPhys.CoerciveForm.EnergySpace d ≃L[ℂ] Q :=
  (MathPhys.CoerciveForm.energyCoordinates d).toContinuousLinearEquivOfBounds (Real.sqrt d.lower)⁻¹ (Real.sqrt d.upper)
    (energy_original_bound d) (MathPhys.CoerciveForm.energy_weighted_bound d)

def EnergyDomain (d : _root_.MathPhys.CoerciveForm Q H) : Type _ :=
  (_root_.MathPhys.CoerciveForm.associatedOperator d).domain

instance energyDomainAddCommGroup : AddCommGroup (EnergyDomain d) :=
  inferInstanceAs (AddCommGroup (_root_.MathPhys.CoerciveForm.associatedOperator d).domain)
instance energyDomainModule : Module ℂ (EnergyDomain d) :=
  inferInstanceAs (Module ℂ (_root_.MathPhys.CoerciveForm.associatedOperator d).domain)

def energyDomainCoordinates : EnergyDomain d ≃ₗ[ℂ] (_root_.MathPhys.CoerciveForm.associatedOperator d).domain :=
  LinearEquiv.refl ℂ (_root_.MathPhys.CoerciveForm.associatedOperator d).domain

def operatorEnergyCoordinate : EnergyDomain d →ₗ[ℂ] MathPhys.CoerciveForm.EnergySpace d :=
  (MathPhys.CoerciveForm.energyCoordinates d).symm.toLinearMap.comp
    ((_root_.MathPhys.CoerciveForm.formCoordinate d).comp (energyDomainCoordinates d).toLinearMap)

lemma operatorEnergyCoordinate_injective : Function.Injective (operatorEnergyCoordinate d) :=
  (MathPhys.CoerciveForm.energyCoordinates d).symm.injective.comp
    ((_root_.MathPhys.CoerciveForm.formCoordinate_injective d).comp (energyDomainCoordinates d).injective)

instance energyDomainNormedAddCommGroup : NormedAddCommGroup (EnergyDomain d) :=
  NormedAddCommGroup.induced _ _ (operatorEnergyCoordinate d) (operatorEnergyCoordinate_injective d)

instance energyDomainInnerProductSpace : InnerProductSpace ℂ (EnergyDomain d) :=
  InnerProductSpace.induced (operatorEnergyCoordinate d)

def operatorEnergyIsometry : EnergyDomain d →ₗᵢ[ℂ] MathPhys.CoerciveForm.EnergySpace d where
  toLinearMap := operatorEnergyCoordinate d
  norm_map' _ := rfl

def solutionEnergy : H →L[ℂ] MathPhys.CoerciveForm.EnergySpace d := (energyEquiv d).symm.toContinuousLinearMap.comp (_root_.MathPhys.CoerciveForm.solution d)

lemma solutionEnergy_equation (u : MathPhys.CoerciveForm.EnergySpace d) (f : H) :
    ⟪u,solutionEnergy d f⟫_ℂ = ⟪d.embedding (MathPhys.CoerciveForm.energyCoordinates d u),f⟫_ℂ := by
  rw [energy_inner]
  change energyForm d (MathPhys.CoerciveForm.energyCoordinates d u) (_root_.MathPhys.CoerciveForm.solution d f) = _
  exact _root_.MathPhys.CoerciveForm.solution_equation d f _

lemma solutionEnergy_dense : DenseRange (solutionEnergy d) := by
  have ho : (solutionEnergy d).rangeᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro u hu
    have hi (f : H) : ⟪d.embedding (MathPhys.CoerciveForm.energyCoordinates d u),f⟫_ℂ = 0 := by
      rw [← solutionEnergy_equation]
      exact ((solutionEnergy d).range.mem_orthogonal' u).mp hu _
        (LinearMap.mem_range_self (solutionEnergy d).toLinearMap f)
    have hz : d.embedding (MathPhys.CoerciveForm.energyCoordinates d u) = 0 :=
      inner_self_eq_zero.mp (hi (d.embedding (MathPhys.CoerciveForm.energyCoordinates d u)))
    have hc : MathPhys.CoerciveForm.energyCoordinates d u = 0 := d.embedding_injective (hz.trans (map_zero d.embedding).symm)
    have he : u = 0 := (MathPhys.CoerciveForm.energyCoordinates d).injective (hc.trans (map_zero (MathPhys.CoerciveForm.energyCoordinates d)).symm)
    simpa only [Submodule.mem_bot] using he
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    ((solutionEnergy d).range.topologicalClosure_eq_top_iff.mpr ho)

lemma operatorEnergy_range : Set.range (operatorEnergyIsometry d) = Set.range (solutionEnergy d) := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨_root_.ContinuousLinearMap.inverseOperator (_root_.MathPhys.CoerciveForm.resolvent d) (_root_.MathPhys.CoerciveForm.resolvent_injective d) (energyDomainCoordinates d v),?_⟩
    rfl
  · rintro ⟨f,rfl⟩
    let x : (_root_.MathPhys.CoerciveForm.associatedOperator d).domain := ⟨_root_.MathPhys.CoerciveForm.resolvent d f,LinearMap.mem_range_self _ f⟩
    refine ⟨(energyDomainCoordinates d).symm x,?_⟩
    change (MathPhys.CoerciveForm.energyCoordinates d).symm (_root_.MathPhys.CoerciveForm.solution d (_root_.ContinuousLinearMap.inverseOperator
      (_root_.MathPhys.CoerciveForm.resolvent d) (_root_.MathPhys.CoerciveForm.resolvent_injective d)
      ⟨_root_.MathPhys.CoerciveForm.resolvent d f,LinearMap.mem_range_self (_root_.MathPhys.CoerciveForm.resolvent d).toLinearMap f⟩)) =
        (MathPhys.CoerciveForm.energyCoordinates d).symm (_root_.MathPhys.CoerciveForm.solution d f)
    rw [_root_.ContinuousLinearMap.inverseOperator_left]

lemma operatorEnergy_dense : DenseRange (operatorEnergyIsometry d) := by
  change Dense (Set.range (operatorEnergyIsometry d))
  rw [operatorEnergy_range]
  exact solutionEnergy_dense d

def formCompletionEquiv : UniformSpace.Completion (EnergyDomain d) ≃ₗᵢ[ℂ] MathPhys.CoerciveForm.EnergySpace d :=
  completionTransportEquiv (operatorEnergyIsometry d) (operatorEnergy_dense d)

lemma formCompletionEquiv_coe (u : EnergyDomain d) :
    formCompletionEquiv d u = operatorEnergyCoordinate d u :=
  completionTransportEquiv_coe _ _ u

def energyDomainEmbedding : EnergyDomain d →L[ℂ] H :=
  d.embedding.comp ((energyEquiv d).toContinuousLinearMap.comp (operatorEnergyIsometry d).toContinuousLinearMap)

def completedEnergyEmbedding : UniformSpace.Completion (EnergyDomain d) →L[ℂ] H :=
  (energyDomainEmbedding d).fromCompletion

lemma completedEnergyEmbedding_intertwines : completedEnergyEmbedding d =
    d.embedding.comp ((energyEquiv d).toContinuousLinearMap.comp
      (formCompletionEquiv d).toContinuousLinearEquiv.toContinuousLinearMap) := by
  apply ContinuousLinearMap.fromCompletion_unique
  intro u
  change energyDomainEmbedding d u = d.embedding
    (energyEquiv d (formCompletionEquiv d (u : UniformSpace.Completion (EnergyDomain d))))
  rw [formCompletionEquiv_coe]
  rfl

lemma completedEnergyEmbedding_range : Set.range (completedEnergyEmbedding d) = Set.range d.embedding := by
  rw [completedEnergyEmbedding_intertwines]
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨energyEquiv d (formCompletionEquiv d u),rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨(formCompletionEquiv d).symm ((energyEquiv d).symm u),by simp⟩

end WeakCoupling.Analysis
