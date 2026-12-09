module

public import MathPhys
public import WeakCoupling.Analysis.HilbertSum.NumberPowers
public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic
public import WeakCoupling.Analysis.HilbertSum.Weighted

/-!
# Finite sectors and weighted number domains

Finite-support vectors are dense in the domains of diagonal number operators. Reciprocal
weights identify these domains with complete Hilbert spaces and provide bounded
embeddings together with exact coordinate formulas.
-/

@[expose] public section
noncomputable section
open scoped Topology InnerProductSpace
open Filter
namespace WeakCoupling.Analysis.HilbertSum

section DiagonalCore
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

lemma scalarDiagonal_graph_iff (a : ℕ → ℝ) (p : lp E 2 × lp E 2) :
    p ∈ (_root_.lp.diagonal E a).graph ↔ ∀ n, p.2 n = (a n : ℂ) • p.1 n := by
  constructor
  · intro h
    obtain ⟨u,hu,hv⟩ := (_root_.lp.diagonal E a).mem_graph_iff.mp h
    intro n
    rw [← hv,_root_.lp.diagonal_apply,hu]
  · intro h
    have hm : p.1 ∈ (_root_.lp.diagonal E a).domain := by
      change Memℓp (fun n => (a n : ℂ) • p.1 n) 2
      convert lp.memℓp p.2 using 1
      exact funext (fun n => (h n).symm)
    exact (_root_.lp.diagonal E a).mem_graph_iff.mpr
      ⟨⟨p.1,hm⟩,rfl,by apply lp.ext;funext n;exact (h n).symm⟩

lemma scalarDiagonal_single_mem (a : ℕ → ℝ) (n : ℕ) (x : E n) :
    lp.single 2 n x ∈ (_root_.lp.diagonal E a).domain := by
  change Memℓp (fun j => (a j : ℂ) • lp.single 2 n x j) 2
  convert lp.memℓp (lp.single 2 n ((a n : ℂ) • x)) using 1
  funext j
  by_cases hj : j = n
  · subst j; simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ hj,smul_zero]

lemma scalarDiagonal_cutoff_mem (a : ℕ → ℝ) (m : ℕ) (u : lp E 2) :
    lp.truncation E m u ∈ (_root_.lp.diagonal E a).domain := by
  rw [lp.truncation_sum]
  exact Submodule.sum_mem _ (fun j hj => scalarDiagonal_single_mem E a j (u j))

lemma scalarDiagonal_dense (a : ℕ → ℝ) : Dense ((_root_.lp.diagonal E a).domain : Set (lp E 2)) := by
  exact lp.diagonal_dense E a

def finiteSectorDomain : Submodule ℂ (lp E 2) :=
  ⨆ m, (lp.truncation E m).toLinearMap.range

lemma sectorCutoff_mem_finiteSectorDomain (m : ℕ) (u : lp E 2) :
    lp.truncation E m u ∈ finiteSectorDomain E :=
  (le_iSup (fun m => (lp.truncation E m).toLinearMap.range) m) ⟨u,rfl⟩

lemma finiteSectorDomain_le (a : ℕ → ℝ) :
    finiteSectorDomain E ≤ (_root_.lp.diagonal E a).domain := by
  apply iSup_le
  intro m u hu
  obtain ⟨v,rfl⟩ := hu
  exact scalarDiagonal_cutoff_mem E a m v

set_option backward.isDefEq.respectTransparency.types false in
lemma finiteSectorDomain_iff (u : lp E 2) :
    u ∈ finiteSectorDomain E ↔ ∃ m : ℕ, ∀ n : ℕ, m < n → u n = 0 := by
  constructor
  · intro hu
    refine Submodule.iSup_induction (fun m => (lp.truncation E m).toLinearMap.range)
      (motive := fun v : lp E 2 => ∃ m : ℕ, ∀ n : ℕ, m < n → v n = 0) hu ?_ ?_ ?_
    · intro m v hv
      obtain ⟨w,rfl⟩ := hv
      refine ⟨m,fun n hn => ?_⟩
      change lp.truncation E m w n = 0
      exact (lp.truncation_apply E m w n).trans (ite_eq_right (not_le_of_gt hn))
    · exact ⟨0,fun n _ => by simp only [lp.coeFn_zero,Pi.zero_apply]⟩
    · intro v w hv hw
      obtain ⟨m,hm⟩ := hv
      obtain ⟨k,hk⟩ := hw
      refine ⟨max m k,fun n hn => ?_⟩
      simp only [lp.coeFn_add,Pi.add_apply,hm n (lt_of_le_of_lt (le_max_left _ _) hn),
        hk n (lt_of_le_of_lt (le_max_right _ _) hn),add_zero]
  · rintro ⟨m,hm⟩
    have he : lp.truncation E m u = u := by
      apply lp.ext
      funext n
      rw [lp.truncation_apply]
      split_ifs with hn
      · rfl
      · exact (hm n (lt_of_not_ge hn)).symm
    rw [← he]
    exact sectorCutoff_mem_finiteSectorDomain E m u

lemma reciprocalFiber_bound (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (n : ℕ) :
    ‖(↑((a n)⁻¹) : ℂ) • (ContinuousLinearMap.id ℂ (E n))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(↑((a n)⁻¹) : ℂ) • x‖ ≤ 1*‖x‖
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (ha n)))]
  exact mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (ha n)) (norm_nonneg _)

def scalarReciprocal (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) : lp E 2 →L[ℂ] lp E 2 :=
  lp.diagonalMap (fun n => (↑((a n)⁻¹) : ℂ) • ContinuousLinearMap.id ℂ (E n))
    zero_le_one (reciprocalFiber_bound E a ha)

lemma scalarReciprocal_apply (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (u : lp E 2) (n : ℕ) :
    scalarReciprocal E a ha u n = (↑((a n)⁻¹) : ℂ) • u n := rfl

lemma scalarReciprocal_norm (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) :
    ‖scalarReciprocal E a ha‖ ≤ 1 :=
  Analysis.diagonalMap_opNorm _ zero_le_one (reciprocalFiber_bound E a ha)

set_option backward.isDefEq.respectTransparency.types false in
lemma scalarReciprocal_product (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (u : lp E 2) :
    (fun n => (a n : ℂ) • scalarReciprocal E a ha u n) = fun n => u n := by
  funext n
  rw [scalarReciprocal_apply,smul_smul]
  have hn : a n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (ha n))
  simp only [← Complex.ofReal_mul,mul_inv_cancel₀ hn,Complex.ofReal_one,one_smul]

lemma scalarReciprocal_mem (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (u : lp E 2) :
    scalarReciprocal E a ha u ∈ (_root_.lp.diagonal E a).domain := by
  change Memℓp (fun n => (a n : ℂ) • scalarReciprocal E a ha u n) 2
  rw [scalarReciprocal_product]
  exact lp.memℓp u

lemma scalarDiagonal_reciprocal (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) (u : lp E 2) :
    _root_.lp.diagonal E a ⟨scalarReciprocal E a ha u,scalarReciprocal_mem E a ha u⟩ = u := by
  apply lp.ext
  exact scalarReciprocal_product E a ha u

set_option backward.isDefEq.respectTransparency.types false in
lemma scalarReciprocal_diagonal (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n)
    (u : (_root_.lp.diagonal E a).domain) :
    scalarReciprocal E a ha (_root_.lp.diagonal E a u) = (u : lp E 2) := by
  apply lp.ext
  funext n
  rw [scalarReciprocal_apply,_root_.lp.diagonal_apply,smul_smul]
  have hn : a n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (ha n))
  simp only [← Complex.ofReal_mul,inv_mul_cancel₀ hn,Complex.ofReal_one,one_smul]

lemma scalarReciprocal_injective (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) :
    Function.Injective (scalarReciprocal E a ha) := by
  intro u v h
  apply lp.ext
  have hh := congrArg (fun z : lp E 2 => fun n => (a n : ℂ) • z n) h
  simpa only [scalarReciprocal_product] using hh

lemma scalarReciprocal_range (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) :
    Set.range (scalarReciprocal E a ha) = ((_root_.lp.diagonal E a).domain : Set (lp E 2)) := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    exact scalarReciprocal_mem E a ha v
  · intro hu
    exact ⟨_root_.lp.diagonal E a ⟨u,hu⟩,scalarReciprocal_diagonal E a ha ⟨u,hu⟩⟩

def DiagonalGraphCoordinates (_a : ℕ → ℝ) : Type _ := lp E 2
instance diagonalGraphNorm (a : ℕ → ℝ) : NormedAddCommGroup (DiagonalGraphCoordinates E a) :=
  inferInstanceAs (NormedAddCommGroup (lp E 2))
instance diagonalGraphInner (a : ℕ → ℝ) : InnerProductSpace ℂ (DiagonalGraphCoordinates E a) :=
  inferInstanceAs (InnerProductSpace ℂ (lp E 2))
instance diagonalGraphComplete (a : ℕ → ℝ) [∀ n, CompleteSpace (E n)] :
    CompleteSpace (DiagonalGraphCoordinates E a) := inferInstanceAs (CompleteSpace (lp E 2))

def diagonalWeightedGraph (a : ℕ → ℝ) (ha : ∀ n, 1 ≤ a n) :
    Analysis.WeightedGraph (lp E 2) (DiagonalGraphCoordinates E a) where
  domain := (_root_.lp.diagonal E a).domain
  embedding := scalarReciprocal E a ha
  embedding_injective := scalarReciprocal_injective E a ha
  embedding_norm_le := scalarReciprocal_norm E a ha
  embedding_dense := by
    change Dense (Set.range (scalarReciprocal E a ha))
    rw [scalarReciprocal_range]
    exact scalarDiagonal_dense E a
  product := (_root_.lp.diagonal E a).toFun
  embedding_mem := scalarReciprocal_mem E a ha
  product_embedding := scalarDiagonal_reciprocal E a ha
  embedding_product := scalarReciprocal_diagonal E a ha

lemma shiftedNumber_weight_one (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    1 ≤ ((n : ℝ)+1)^r := Real.one_le_rpow (by have h := Nat.cast_nonneg (α := ℝ) n; linarith) hr

abbrev NumberPowerCoordinates (r : ℝ) := DiagonalGraphCoordinates E (fun n => ((n : ℝ)+1)^r)
def numberWeightedGraph (r : ℝ) (hr : 0 ≤ r) :
    Analysis.WeightedGraph (lp E 2) (NumberPowerCoordinates E r) :=
  diagonalWeightedGraph E (fun n => ((n : ℝ)+1)^r) (shiftedNumber_weight_one r hr)

section SelfAdjoint
variable [∀ n, CompleteSpace (E n)]

end SelfAdjoint

lemma numberGraphEmbedding_apply (r : ℝ) (hr : 0 ≤ r) (v : NumberPowerCoordinates E r) (n : ℕ) :
    (numberWeightedGraph E r hr).embedding v n =
      (↑(((n : ℝ)+1)^(-r)) : ℂ) • (show lp E 2 from v) n := by
  change (↑((((n : ℝ)+1)^r)⁻¹) : ℂ) • (show lp E 2 from v) n = _
  rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ)+1)]

set_option backward.isDefEq.respectTransparency.types false in

def numberGraphCopy (r : ℝ) : lp E 2 ≃ₗᵢ[ℂ] NumberPowerCoordinates E r :=
  LinearIsometryEquiv.refl ℂ (lp E 2)

end DiagonalCore

end WeakCoupling.Analysis.HilbertSum
