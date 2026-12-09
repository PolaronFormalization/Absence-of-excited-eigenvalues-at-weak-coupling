module

public import WeakCoupling.Kernel.Regularity.InputUniform
public import WeakCoupling.Kernel.Regularity.ExtendedRegularity
public import WeakCoupling.Analysis.Calculus.DerivativeBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Fréchet bounds for the kernel inputs

Coordinate derivative estimates yield uniform bounds through order three for the ground source and extended auxiliary resolvents. Bounded extension from the high-particle sector preserves these estimates.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance fockReal : NormedSpace ℝ Fock.Space := NormedSpace.restrictScalars ℝ ℂ _
local instance highGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance endGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance endReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance fockEndGroup : NormedAddCommGroup (Fock.Space →L[ℂ] Fock.Space) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance fockEndReal : NormedSpace ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Fock.Space)).toNormedSpace

local instance endBounded (n : ℕ) : IsBoundedSMul ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  NormedSpace.toIsBoundedSMul
local instance fockEndBounded : IsBoundedSMul ℝ (Fock.Space →L[ℂ] Fock.Space) :=
  NormedSpace.toIsBoundedSMul
local instance extensionGroup (n : ℕ) : NormedAddCommGroup
    ((Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) →L[ℝ] (Fock.Space →L[ℂ] Fock.Space)) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Expected-type normalization of the existing zero-extension map. -/
private def realExtension (n : ℕ) :
    (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) →L[ℝ] (Fock.Space →L[ℂ] Fock.Space) := by
  simpa only [] using! extendEnd n

private theorem three_pow_le (k : ℕ) (hk : k ≤ 3) : (3 : ℝ)^k ≤ 27 := by
  interval_cases k <;> norm_num

theorem groundSource_iteratedFDeriv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (k : ℕ) (_hk : k ≤ 3) (q : Fin 3 → ℝ),
      ‖iteratedFDeriv ℝ k
        (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C*|g| := by
  obtain ⟨C,hC,hB⟩ := groundSource_derivatives_common
  refine ⟨27*C,by positivity,?_⟩
  intro g e he hg hs k hk q
  let F := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs
  have hF : ContDiff ℝ 3 F := by
    simpa only [F,Function.comp_def] using!
      (Resolvent.Regularity.groundSourceVector_contDiff g e he hg hs).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hN := Analysis.Calculus.iteratedFDeriv_norm_le_multiIndex k F (hF.of_le (by exact_mod_cast hk))
    (C*|g|) (mul_nonneg hC.le (abs_nonneg g)) q (fun a ha => hB g e he hg hs a (by omega) q)
  have hMul := mul_le_mul_of_nonneg_right (three_pow_le k hk) (mul_nonneg hC.le (abs_nonneg g))
  exact hN.trans (by simpa only [mul_assoc,Nat.cast_ofNat] using! hMul)

theorem extendedResolvent_iteratedFDeriv_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (e : ℝ) (_hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
      (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
      (k : ℕ) (_hk : k ≤ 3) (q : Fin 3 → ℝ),
      ‖iteratedFDeriv ℝ k
        (fun t => Resolvent.Auxiliary.extendedResolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := resolvent_derivatives_common
  let M := 1+‖realExtension 0‖+‖realExtension 1‖+‖realExtension 2‖
  have hM : 0 < M := by dsimp [M]; positivity
  have hMn (n : ℕ) (hn : n ≤ 2) : ‖realExtension n‖ ≤ M := by
    interval_cases n <;> dsimp [M] <;> nlinarith [norm_nonneg (realExtension 0),norm_nonneg (realExtension 1),norm_nonneg (realExtension 2)]
  refine ⟨M*(27*C),by positivity,?_⟩
  intro n e hn he g hg hs k hk q
  let F := fun t : Fin 3 → ℝ => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs
  have hF : ContDiff ℝ 3 F := by
    simpa only [F,Function.comp_def] using!
      (Resolvent.Regularity.resolvent_contDiff g n e hn he hg hs).comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
  have hN := Analysis.Calculus.iteratedFDeriv_norm_le_multiIndex k F (hF.of_le (by exact_mod_cast hk)) C hC.le q
    (fun a ha => hB n e hn he g hg hs a (by omega) q)
  have hNF : ‖iteratedFDeriv ℝ k F q‖ ≤ 27*C :=
    hN.trans (mul_le_mul_of_nonneg_right (three_pow_le k hk) hC.le)
  have hpost := (realExtension n).norm_iteratedFDeriv_comp_left (x := q) hF.contDiffAt (by exact_mod_cast hk)
  have hpost' : ‖iteratedFDeriv ℝ k
      (fun t => Resolvent.Auxiliary.extendedResolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤
      ‖realExtension n‖*‖iteratedFDeriv ℝ k F q‖ := by
    simpa only [Function.comp_def,realExtension,extendEnd,Resolvent.Auxiliary.extendedResolvent,F] using! hpost
  exact hpost'.trans (mul_le_mul (hMn n hn) hNF (norm_nonneg _) hM.le)

end WeakCoupling.Kernel.Regularity
