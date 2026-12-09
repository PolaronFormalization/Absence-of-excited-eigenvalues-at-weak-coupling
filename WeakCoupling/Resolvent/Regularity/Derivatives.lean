module

public import WeakCoupling.Resolvent.Regularity.ResolventBounds
public import WeakCoupling.Resolvent.Regularity.SourceDerivativesCompositionFinalBounds
public import WeakCoupling.Resolvent.Regularity.WeightedSource
public import WeakCoupling.Resolvent.Auxiliary.Construction

/-!
# Uniform resolvent derivatives

The auxiliary resolvent and singular-source solution have momentum derivatives through order three. Their norm bounds are uniform in the reference energy and the allowed coupling range.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

set_option autoImplicit false

noncomputable section
namespace WeakCoupling.Resolvent.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance finalHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance finalEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance finalEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace
local instance finalFockReal : NormedSpace ℝ Fock.Space := NormedSpace.restrictScalars ℝ ℂ _

def DerivativeBounds (C : (Fin 3 → ℕ) → ℝ) (Cw e : ℝ)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) : Prop :=
  (∀ (n : ℕ), n ≤ 2 → ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.resolvent n e p he g hg hs)) ∧
  ContDiff ℝ 3 (fun p : Fock.Momentum => Resolvent.Auxiliary.groundSourceVector e p he g hg hs) ∧
  (∀ (alpha : Fin 3 → ℕ), (∑ i, alpha i) ≤ 3 → ∀ (n : ℕ), n ≤ 2 → ∀ q : Fin 3 → ℝ,
    Analysis.Calculus.coordinateMultiPartial alpha
      (fun t => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q =
      (Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2).comp
        ((resolventMiddleJet alpha n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he g hg hs).comp
          (Resolvent.Auxiliary.physicalFreeInverse n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he.2)) ∧
    ‖resolventMiddleJet alpha n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he g hg hs‖ ≤ C alpha ∧
    ‖Analysis.Calculus.coordinateMultiPartial alpha
      (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C alpha*|g|) ∧
  (∀ p : Fock.Momentum, Resolvent.Auxiliary.groundSourceVector e p he g hg hs ∈ Hamiltonian.HighSectorSpace 1 ∧
    (Resolvent.Auxiliary.energyEmbedding 1 e p he.2 (groundSourceWeighted g e p he hg hs) : Fock.Space) =
      Resolvent.Auxiliary.groundSourceVector e p he g hg hs ∧
    ‖groundSourceWeighted g e p he hg hs‖ ≤ Cw*|g|)

theorem derivative_bounds_uniform : ∃ C : (Fin 3 → ℕ) → ℝ, ∃ Cw : ℝ,
    (∀ alpha, 0 < C alpha) ∧ 0 < Cw ∧
    ∀ (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
      (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2), DerivativeBounds C Cw e he g hg hs := by
  classical
  have hEach (alpha : Fin 3 → ℕ) : ∃ C : ℝ, 0 < C ∧
      ∀ (_ha : (∑ i, alpha i) ≤ 3) (g e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
        (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2) (n : ℕ) (hn : n ≤ 2) (q : Fin 3 → ℝ),
        ‖resolventMiddleJet alpha n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) he g hg hs‖ ≤ C ∧
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun t => Resolvent.Auxiliary.groundSourceVector e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C*|g| := by
    by_cases ha : (∑ i, alpha i) ≤ 3
    · obtain ⟨CR,hCR,hR⟩ := resolventMiddleJet_uniform alpha ha
      obtain ⟨CH,hCH,hH⟩ := groundSourceVector_derivatives_uniform alpha ha
      refine ⟨CR+CH,add_pos hCR hCH,?_⟩
      intro _ g e he hg hs n hn q
      constructor
      · exact (hR n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm q) hn he g hg hs).trans (le_add_of_nonneg_right hCH.le)
      · have h := hH g e he hg hs q
        exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCR.le) (abs_nonneg g))
    · exact ⟨1,one_pos,fun h => False.elim (ha h)⟩
  choose C hC hBounds using hEach
  obtain ⟨Cw,hCw,hW⟩ := groundSourceWeighted_uniform_linear
  refine ⟨C,Cw,hC,hCw,?_⟩
  intro e he g hg hs
  refine ⟨?_,?_,?_,?_⟩
  · intro n hn
    simpa only [] using! resolvent_contDiff g n e hn he hg hs
  · simpa only [] using! groundSourceVector_contDiff g e he hg hs
  · intro alpha ha n hn q
    exact ⟨resolvent_multiPartial_factor alpha ha n e hn he g hg hs q,
      hBounds alpha ha g e he hg hs n hn q⟩
  · intro p
    exact ⟨groundSourceVector_mem_high g e p he hg hs,
      groundSourceWeighted_physical g e p he hg hs,hW g e p he hg hs⟩

theorem derivative_bounds : ∃ C : (Fin 3 → ℕ) → ℝ, ∃ Cw s : ℝ,
    (∀ alpha, 0 < C alpha) ∧ 0 < Cw ∧ 0 < s ∧ ∀ g : ℝ, |g| < s →
      ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
      ∃ hg : |g| ≤ 1, ∃ hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
        DerivativeBounds C Cw (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hs := by
  obtain ⟨C,Cw,hC,hCw,hAll⟩ := derivative_bounds_uniform
  obtain ⟨s,hs,hGround⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨C,Cw,s,hC,hCw,hs,?_⟩
  intro g hg
  obtain ⟨he,hg1,hsmall,_⟩ := hGround g hg
  exact ⟨he,hg1,hsmall,hAll _ he g hg1 hsmall⟩

end WeakCoupling.Resolvent.Regularity
