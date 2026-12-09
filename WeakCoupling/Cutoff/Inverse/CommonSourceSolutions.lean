module

public import WeakCoupling.Cutoff.Inverse.SourceLoads

/-!
# Source solutions in a common energy space

Adjoints of the coordinate changes transport the source loads compatibly with the energy
inverses. The resulting common-space solutions agree with the coordinate transports of
the cutoff and singular weak solutions.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Cutoff.Inverse

theorem highEnergyCoordinateChange_adjoint_load (P Q : Fock.Momentum) (n : ℕ)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace Q n)) :
    (highEnergyCoordinateChange P Q n).adjoint
      (Analysis.Forms.loadRiesz (F.comp (highEnergyCoordinateChange Q P n))) = Analysis.Forms.loadRiesz F := by
  apply Analysis.Forms.loadRiesz_unique
  intro w
  rw [(highEnergyCoordinateChange P Q n).adjoint_inner_right]
  rw [← Analysis.Forms.loadRiesz_spec]
  change F w = F (highEnergyCoordinateChange Q P n (highEnergyCoordinateChange P Q n w))
  rw [highEnergyCoordinateChange_cancel]

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def referenceSourceSolution (Λ : Analysis.PositiveCutoff) : Hamiltonian.HighEnergySpace (-p0) n :=
  referenceInverse n e p0 p hn he g hg hsmall Λ
    (Analysis.Forms.loadRiesz (referenceSourceLoad g p0 p n Λ.val))

def singularReferenceSourceSolution : Hamiltonian.HighEnergySpace (-p0) n :=
  singularReferenceInverse n e p0 p hn he g hg hsmall
    (Analysis.Forms.loadRiesz (singularReferenceSourceLoad g p0 p n))

theorem referenceSourceSolution_eq (Λ : Analysis.PositiveCutoff) :
    referenceSourceSolution n e p0 p hn he g hg hsmall Λ =
      highEnergyCoordinateChange (-p0) (-p) n
        (dualSolution n e p hn he g hg hsmall Λ
          (sourceLoad g (-p) n Λ.val)) := by
  change highEnergyCoordinateChange (-p0) (-p) n
    (energyInverse n e p hn he g hg hsmall Λ
      ((highEnergyCoordinateChange (-p0) (-p) n).adjoint
        (Analysis.Forms.loadRiesz ((sourceLoad g (-p) n Λ.val).comp
          (highEnergyCoordinateChange (-p) (-p0) n))))) = _
  rw [highEnergyCoordinateChange_adjoint_load,energyInverse_load]

theorem singularReferenceSourceSolution_eq :
    singularReferenceSourceSolution n e p0 p hn he g hg hsmall =
      highEnergyCoordinateChange (-p0) (-p) n
        (Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall
          (Analysis.Forms.loadRiesz (singularSourceLoad g (-p) n))) := by
  change highEnergyCoordinateChange (-p0) (-p) n
    (Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall
      ((highEnergyCoordinateChange (-p0) (-p) n).adjoint
        (Analysis.Forms.loadRiesz ((singularSourceLoad g (-p) n).comp
          (highEnergyCoordinateChange (-p) (-p0) n))))) = _
  rw [highEnergyCoordinateChange_adjoint_load]

end WeakCoupling.Cutoff.Inverse
