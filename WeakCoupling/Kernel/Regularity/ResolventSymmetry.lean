module

public import WeakCoupling.Kernel.Regularity.SourceSymmetry
public import WeakCoupling.Symmetry.Hamiltonian

/-!
# Self-adjointness of auxiliary resolvents

Hermitian symmetry of the auxiliary form implies self-adjointness of its bounded physical resolvent and the resulting pairing identities.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

/- Full original energy-domain uniqueness, with the actual shifted form. -/
include hn he hg hs in
theorem shiftedWeak_unique (u v : Hamiltonian.HighEnergySpace (-p) n)
    (h : ∀ w : Hamiltonian.HighEnergySpace (-p) n,
      (Hamiltonian.compressedForm g (-p) n none).form w u -
          ((e-1+(n : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n u⟫_ℂ =
      (Hamiltonian.compressedForm g (-p) n none).form w v -
          ((e-1+(n : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-p) n w,Hamiltonian.highEnergyEmbedding (-p) n v⟫_ℂ) : u = v := by
  let T := Resolvent.Auxiliary.compressedEnergyOperator n e p hn he g
  let Q := Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hs
  have hl : Function.LeftInverse Q T := by
    intro x
    have hh := congrArg (fun A : Hamiltonian.HighEnergySpace (-p) n →L[ℂ] Hamiltonian.HighEnergySpace (-p) n => A x)
      (Resolvent.Auxiliary.compressedEnergyInverse_left n e p hn he g hg hs)
    exact hh
  apply hl.injective
  apply ext_inner_left ℂ
  intro w
  exact (Resolvent.Auxiliary.compressedEnergyOperator_spec n e p hn he g w u).trans
    ((h w).trans (Resolvent.Auxiliary.compressedEnergyOperator_spec n e p hn he g w v).symm)

theorem physicalEnergySolution_shiftedWeak (f : Hamiltonian.HighSectorSpace n)
    (w : Hamiltonian.HighEnergySpace (-p) n) :
    (Hamiltonian.compressedForm g (-p) n none).form w
        (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f) -
      ((e-1+(n : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-p) n w,
        Hamiltonian.highEnergyEmbedding (-p) n (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f)⟫_ℂ =
      ⟪Hamiltonian.highEnergyEmbedding (-p) n w,f⟫_ℂ := by
  have h := Resolvent.Auxiliary.resolvent_weak n e p hn he g hg hs f w
  change (Hamiltonian.form g (-p) none).form w
      (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f) -
      ((e-1+(n : ℝ) : ℝ) : ℂ) *
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f : EnergySpace (-p))⟫_ℂ = _
  calc
    _ = (Hamiltonian.form g (-p) none).form w
        (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f) +
        ((1-(n : ℝ)-e : ℝ) : ℂ) *
        ⟪Energy.embedding (-p) (w : EnergySpace (-p)),
          Energy.embedding (-p) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f : EnergySpace (-p))⟫_ℂ := by
      push_cast
      ring
    _ = _ := h

theorem auxiliaryPhysicalEnergySolution_conjugation (f : Hamiltonian.HighSectorSpace n) :
    Symmetry.highEnergyConjugation (-p) n (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f) =
      Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs (Symmetry.highSectorConjugation n f) := by
  apply shiftedWeak_unique n e p hn he g hg hs
  intro w
  have hc := Symmetry.compressedWeak_conjugation g (e-1+(n : ℝ)) (-p) n none
    (Resolvent.Auxiliary.physicalLoad n p f) (Resolvent.Auxiliary.physicalEnergySolution n e p hn he g hg hs f)
    (physicalEnergySolution_shiftedWeak n e p hn he g hg hs f)
  rw [hc w,physicalEnergySolution_shiftedWeak n e p hn he g hg hs]
  change (starRingEnd ℂ) ⟪Energy.embedding (-p)
    (Symmetry.energyConjugation (-p) (w : EnergySpace (-p))), (f : Fock.Space)⟫_ℂ =
      ⟪Energy.embedding (-p) (w : EnergySpace (-p)), Energy.Domains.conjugation (f : Fock.Space)⟫_ℂ
  rw [Symmetry.energyConjugation_intertwines,Symmetry.fockConjugation_inner_flip]

end WeakCoupling.Kernel.Regularity
