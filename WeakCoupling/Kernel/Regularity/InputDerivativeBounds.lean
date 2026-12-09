module

public import WeakCoupling.Resolvent.Regularity.ResolventBounds
public import WeakCoupling.Resolvent.Regularity.SourceDerivativesCompositionFinalBounds

/-!
# Derivative bounds for auxiliary inputs

The auxiliary resolvent and ground source satisfy parameter-uniform derivative estimates. Contractive weight factors transfer the middle inverse bounds to the physical resolvent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace WeakCoupling.Kernel.Regularity

open scoped WeakCoupling.Analysis.BoundedEndReal
local instance inputHighGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n) :=
  Submodule.normedAddCommGroup (Hamiltonian.HighSectorSpace n)
local instance inputEndGroup (n : ℕ) : NormedAddCommGroup (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance inputEndReal (n : ℕ) : NormedSpace ℝ (Hamiltonian.HighSectorSpace n →L[ℂ] Hamiltonian.HighSectorSpace n) :=
  (Analysis.BoundedEndReal.realNormedAlgebra (E := Hamiltonian.HighSectorSpace n)).toNormedSpace

/-- The physical resolvent jet itself inherits the uniform bound of its
middle factor, since both surrounding G factors are contractions. -/
theorem auxiliaryResolvent_derivatives_uniform :
    ∀ alpha : Fin 3 → ℕ, (∑ i, alpha i) ≤ 3 → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (e : ℝ) (_hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
        (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
        (q : Fin 3 → ℝ),
        ‖Analysis.Calculus.coordinateMultiPartial alpha
          (fun t => Resolvent.Auxiliary.resolvent n e ((EuclideanSpace.equiv (Fin 3) ℝ).symm t) he g hg hs) q‖ ≤ C := by
  intro alpha ha
  obtain ⟨C,hC,hB⟩ := Resolvent.Regularity.resolventMiddleJet_uniform alpha ha
  refine ⟨C,hC,?_⟩
  intro n e hn he g hg hs q
  rw [Resolvent.Regularity.resolvent_multiPartial_factor alpha ha n e hn he g hg hs q]
  let p := (EuclideanSpace.equiv (Fin 3) ℝ).symm q
  let G := Resolvent.Auxiliary.physicalFreeInverse n e p he.2
  let B := Resolvent.Regularity.resolventMiddleJet alpha n e p he g hg hs
  have hG : ‖G‖ ≤ 1 := Resolvent.Auxiliary.physicalFreeInverse_norm_le n e p he.2
  have hBn : ‖B‖ ≤ C := hB n e p hn he g hg hs
  have hi : ‖B.comp G‖ ≤ C :=
    (B.opNorm_comp_le G).trans (by nlinarith [norm_nonneg G,norm_nonneg B])
  exact (G.opNorm_comp_le (B.comp G)).trans
    (by nlinarith [norm_nonneg G,norm_nonneg (B.comp G)])

end WeakCoupling.Kernel.Regularity
