module

public import WeakCoupling.Resolvent.Auxiliary.CompressedInverse
public import WeakCoupling.Symmetry.SourceLoads

/-!
# Resolvent extensions and source solutions

The compressed resolvents are extended by zero to the full Fock space. Applying the inverse form to the singular source defines its energy-space solution, physical vector, and real self-energy pairing.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Resolvent.Auxiliary

variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : resolventConstant * |g| ≤ 1/2)

def extendedResolvent : Fock.Space →L[ℂ] Fock.Space :=
  (Hamiltonian.HighSectorSpace n).subtypeL.comp
    ((resolvent n e p he g hg hsmall).comp (Hamiltonian.highSectorProject n))

theorem extendedResolvent_on_high (f : Hamiltonian.HighSectorSpace n) :
    extendedResolvent n e p he g hg hsmall (f : Fock.Space) =
      (resolvent n e p he g hg hsmall f : Fock.Space) := by
  have hf : Hamiltonian.highSectorProject n (f : Fock.Space) = f := by
    apply Subtype.ext
    exact (Hamiltonian.highSector_mem_iff n f).mp f.property
  change (resolvent n e p he g hg hsmall (Hamiltonian.highSectorProject n (f : Fock.Space)) : Fock.Space) = _
  rw [hf]

theorem extendedResolvent_discarded (f : Fock.Space) (hf : Fock.highSectorProjection n f = 0) :
    extendedResolvent n e p he g hg hsmall f = 0 := by
  have hp : Hamiltonian.highSectorProject n f = 0 := by apply Subtype.ext; exact hf
  change (resolvent n e p he g hg hsmall (Hamiltonian.highSectorProject n f) : Fock.Space) = 0
  rw [hp,map_zero]
  rfl

def z : Fock.Space →L[ℂ] Fock.Space := extendedResolvent 0 e p he g hg hsmall

def y : Fock.Space →L[ℂ] Fock.Space := extendedResolvent 1 e p he g hg hsmall

def x (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  extendedResolvent 2 e (-P) he g hg hsmall

def groundSourceEnergy : Hamiltonian.HighEnergySpace (-p) 1 :=
  dualSolution 1 e p (by norm_num) he g hg hsmall (Symmetry.highFiberSourceLoad g (-p) 1)

def groundSourceVector : Fock.Space :=
  Energy.embedding (-p) (groundSourceEnergy e p he g hg hsmall : EnergySpace (-p))

def selfEnergy : ℝ :=
  -(Symmetry.highFiberSourceLoad g (-p) 1 (groundSourceEnergy e p he g hg hsmall)).re

theorem groundSourceEnergy_weak (w : Hamiltonian.HighEnergySpace (-p) 1) :
    (Hamiltonian.form g (-p) none).form (w : EnergySpace (-p))
      (groundSourceEnergy e p he g hg hsmall : EnergySpace (-p)) -
      (e : ℂ)*⟪Energy.embedding (-p) (w : EnergySpace (-p)),
        Energy.embedding (-p) (groundSourceEnergy e p he g hg hsmall : EnergySpace (-p))⟫_ℂ =
      Symmetry.highFiberSourceLoad g (-p) 1 w := by
  have h := dualSolution_weak 1 e p (by norm_num) he g hg hsmall (Symmetry.highFiberSourceLoad g (-p) 1) w
  simpa only [Nat.cast_one,sub_self,zero_sub,zero_add,Complex.ofReal_neg,neg_mul,
    sub_eq_add_neg,groundSourceEnergy] using h

theorem groundSourceEnergy_value_real :
    (Symmetry.highFiberSourceLoad g (-p) 1 (groundSourceEnergy e p he g hg hsmall)).im = 0 := by
  let u := groundSourceEnergy e p he g hg hsmall
  have hs := groundSourceEnergy_weak e p he g hg hsmall u
  change (Hamiltonian.form g (-p) none).form (u : EnergySpace (-p)) u -
    (e : ℂ)*⟪Energy.embedding (-p) (u : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ =
      Symmetry.highFiberSourceLoad g (-p) 1 u at hs
  have hf := (Hamiltonian.form g (-p) none).hermitian (u : EnergySpace (-p)) u
  have hfi := congrArg Complex.im hf
  simp only [Complex.star_def,Complex.conj_im] at hfi
  have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ)
    (Energy.embedding (-p) (u : EnergySpace (-p))) (Energy.embedding (-p) (u : EnergySpace (-p))))
  simp only [Complex.conj_im] at hi
  have hform0 : ((Hamiltonian.form g (-p) none).form (u : EnergySpace (-p)) u).im = 0 := by linarith
  have hinner0 : (⟪Energy.embedding (-p) (u : EnergySpace (-p)),Energy.embedding (-p) (u : EnergySpace (-p))⟫_ℂ).im = 0 := by linarith
  have hsi := congrArg Complex.im hs
  simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hsi
  rw [hform0,hinner0,mul_zero,sub_zero] at hsi
  exact hsi.symm

end WeakCoupling.Resolvent.Auxiliary
