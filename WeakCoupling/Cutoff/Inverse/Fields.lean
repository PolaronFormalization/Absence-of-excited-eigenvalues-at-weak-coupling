module

public import WeakCoupling.Cutoff.Inverse.PhysicalResolvent
public import WeakCoupling.Cutoff.Inverse.SourceAnchors

/-!
# Cutoff resolvents and their auxiliary vectors

The compressed cutoff resolvent extends to Fock space by projecting away the discarded
sectors. Applying it to the specified sources defines the auxiliary cutoff vectors and
establishes the extension's norm bound.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (Λ : Analysis.PositiveCutoff) (g : ℝ) (hg : |g| ≤ 1)
    (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def extendedResolvent : Fock.Space →L[ℂ] Fock.Space :=
  (Hamiltonian.HighSectorSpace n).subtypeL.comp
    ((resolvent n e p he Λ g hg hsmall).comp (Hamiltonian.highSectorProject n))

theorem extendedResolvent_on_high (f : Hamiltonian.HighSectorSpace n) :
    extendedResolvent n e p he Λ g hg hsmall (f : Fock.Space) =
      (resolvent n e p he Λ g hg hsmall f : Fock.Space) := by
  have hf : Hamiltonian.highSectorProject n (f : Fock.Space) = f := by
    apply Subtype.ext
    exact (Hamiltonian.highSector_mem_iff n f).mp f.property
  change (resolvent n e p he Λ g hg hsmall (Hamiltonian.highSectorProject n (f : Fock.Space)) : Fock.Space) = _
  rw [hf]

theorem extendedResolvent_discarded (f : Fock.Space) (hf : Fock.highSectorProjection n f=0) :
    extendedResolvent n e p he Λ g hg hsmall f=0 := by
  have hp : Hamiltonian.highSectorProject n f=0 := by apply Subtype.ext; exact hf
  change (resolvent n e p he Λ g hg hsmall (Hamiltonian.highSectorProject n f) : Fock.Space)=0
  rw [hp,map_zero]
  rfl

theorem extendedResolvent_norm_le :
    ‖extendedResolvent n e p he Λ g hg hsmall‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  have hp : ‖Hamiltonian.highSectorProject n f‖ ≤ ‖f‖ := Fock.highSectorProjection_norm_le n f
  change ‖resolvent n e p he Λ g hg hsmall (Hamiltonian.highSectorProject n f)‖ ≤ 2*‖f‖
  exact ((resolvent n e p he Λ g hg hsmall).le_opNorm _).trans
    (mul_le_mul (resolvent_norm_le n e p he Λ g hg hsmall) hp (norm_nonneg _) (by norm_num))

def z : Fock.Space →L[ℂ] Fock.Space :=
  extendedResolvent 0 e p he Λ g hg hsmall

def y : Fock.Space →L[ℂ] Fock.Space :=
  extendedResolvent 1 e p he Λ g hg hsmall

def x (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  extendedResolvent 2 e (-P) he Λ g hg hsmall

end WeakCoupling.Cutoff.Inverse
