module

public import WeakCoupling.Kernel.Regularity.InputDerivativeBounds

/-!
# Uniform constants for kernel inputs

The derivative bounds for the source vectors and auxiliary resolvents are combined with common constants on the allowed coupling and energy ranges.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance uniformHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance uniformEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance uniformEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace

private theorem in_orderThree_box (alpha : Fin 3 → ℕ) (ha : (∑ i,alpha i) ≤ 3) :
    alpha ∈ Analysis.Calculus.multiIndexBox (fun _ : Fin 3 => 3) := by
  apply (Analysis.Calculus.mem_multiIndexBox _ alpha).mpr
  intro i
  exact (Finset.single_le_sum (fun j _ => Nat.zero_le (alpha j)) (Finset.mem_univ i)).trans ha

private theorem choose_common (K : (Fin 3 → ℕ) → ℝ) (hK : ∀ a,0 < K a) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Fin 3 → ℕ, (∑ i,a i) ≤ 3 → K a ≤ C := by
  classical
  let S := Analysis.Calculus.multiIndexBox (fun _ : Fin 3 => 3)
  have hsum : 0 ≤ ∑ a ∈ S,K a := Finset.sum_nonneg (fun a _ => (hK a).le)
  refine ⟨(∑ a ∈ S,K a)+1,by linarith,?_⟩
  intro a ha
  have h := Finset.single_le_sum (s := S) (f := K) (fun b _ => (hK b).le)
    (in_orderThree_box a ha)
  exact h.trans (le_add_of_nonneg_right zero_le_one)

theorem groundSource_derivatives_common : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (alpha : Fin 3 → ℕ)
      (_ha : (∑ i,alpha i) ≤ 3) (q : Fin 3 → ℝ),
      ‖Analysis.Calculus.coordinateMultiPartial alpha
        (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C*|g| := by
  classical
  have heach (a : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
        (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        (∑ i,a i) ≤ 3 → ‖Analysis.Calculus.coordinateMultiPartial a
          (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C*|g| := by
    by_cases ha : (∑ i,a i) ≤ 3
    · obtain ⟨C,hC,hB⟩ := Resolvent.Regularity.groundSourceVector_derivatives_uniform a ha
      exact ⟨C,hC,fun g e he hg hs q _ => hB g e he hg hs q⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ h => False.elim (ha h)⟩
  choose K hK hB using heach
  obtain ⟨C,hC,hCommon⟩ := choose_common K hK
  refine ⟨C,hC,?_⟩
  intro g e he hg hs a ha q
  exact (hB a g e he hg hs q ha).trans
    (mul_le_mul_of_nonneg_right (hCommon a ha) (abs_nonneg g))

theorem resolvent_derivatives_common : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (e : ℝ) (_hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (alpha : Fin 3 → ℕ) (_ha : (∑ i,alpha i) ≤ 3) (q : Fin 3 → ℝ),
      ‖Analysis.Calculus.coordinateMultiPartial alpha
        (fun t => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C := by
  classical
  have heach (a : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (e : ℝ) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
        (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (q : Fin 3 → ℝ),
        (∑ i,a i) ≤ 3 → ‖Analysis.Calculus.coordinateMultiPartial a
          (fun t => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C := by
    by_cases ha : (∑ i,a i) ≤ 3
    · obtain ⟨C,hC,hB⟩ := auxiliaryResolvent_derivatives_uniform a ha
      exact ⟨C,hC,fun n e hn he g hg hs q _ => hB n e hn he g hg hs q⟩
    · exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ h => False.elim (ha h)⟩
  choose K hK hB using heach
  obtain ⟨C,hC,hCommon⟩ := choose_common K hK
  refine ⟨C,hC,?_⟩
  intro n e hn he g hg hs a ha q
  exact (hB a n e hn he g hg hs q ha).trans (hCommon a ha)

end WeakCoupling.Kernel.Regularity
