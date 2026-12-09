module

public import WeakCoupling.Symmetry.SourceLoads
public import WeakCoupling.Symmetry.WeakEquations

/-!
# Coercive Transport

Reflection and conjugation preserve the weak solutions of compressed coercive forms.
Uniqueness identifies the transported solutions with those obtained by inverting the
corresponding shifted form representatives.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

structure CompressedCoercivity (g lam : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) where
  operator : Hamiltonian.HighEnergySpace P n →L[ℂ] Hamiltonian.HighEnergySpace P n
  selfadjoint : operator.adjoint = operator
  lower : ℝ
  positive : 0 < lower
  bound : ∀ u, lower*‖u‖^2 ≤ (⟪u,operator u⟫_ℂ).re
  representative : ∀ w u, ⟪w,operator u⟫_ℂ = (Hamiltonian.compressedForm g P n i).form w u -
    (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n u⟫_ℂ

def compressedCoerciveSolution {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n)) : Hamiltonian.HighEnergySpace P n :=
  Analysis.Forms.coerciveEnergyInverse d.operator d.selfadjoint d.positive d.bound (Analysis.Forms.loadRiesz F)

theorem compressedCoerciveSolution_equation {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n)) (w : Hamiltonian.HighEnergySpace P n) :
    (Hamiltonian.compressedForm g P n i).form w (compressedCoerciveSolution d F) -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n (compressedCoerciveSolution d F)⟫_ℂ = F w := by
  rw [← d.representative]
  exact Analysis.Forms.coerciveEnergyInverse_load d.operator d.selfadjoint d.positive d.bound F w

theorem compressedCoerciveSolution_unique {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n)) (x : Hamiltonian.HighEnergySpace P n)
    (hx : ∀ w, (Hamiltonian.compressedForm g P n i).form w x -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n x⟫_ℂ = F w) :
    x = compressedCoerciveSolution d F := by
  apply coercive_weak_unique d.operator d.selfadjoint d.lower d.positive d.bound
  intro w
  rw [d.representative,d.representative,hx,compressedCoerciveSolution_equation]

theorem compressedCoerciveSolution_conjugation {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (F F' : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n))
    (hF : ∀ w, F' w = (starRingEnd ℂ) (F (highEnergyConjugation P n w))) :
    highEnergyConjugation P n (compressedCoerciveSolution d F) = compressedCoerciveSolution d F' := by
  apply compressedCoerciveSolution_unique d F'
  intro w
  have h := compressedWeak_conjugation g lam P n i F (compressedCoerciveSolution d F)
    (compressedCoerciveSolution_equation d F) w
  exact h.trans (hF w).symm

theorem compressedCoerciveSolution_reflection {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (d' : CompressedCoercivity g lam (-P) n i)
    (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n)) (F' : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-P) n))
    (hF : ∀ w, F' w = F (highEnergyReflectionInv P n w)) :
    highEnergyReflection P n (compressedCoerciveSolution d F) = compressedCoerciveSolution d' F' := by
  apply compressedCoerciveSolution_unique d' F'
  intro w
  have h := compressedWeak_reflection g lam P n i F (compressedCoerciveSolution d F)
    (compressedCoerciveSolution_equation d F) w
  exact h.trans (hF w).symm

theorem compressedSingularSolution_conjugation {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i) :
    highEnergyConjugation P n (compressedCoerciveSolution d (highFiberSourceLoad g P n)) =
      compressedCoerciveSolution d (highFiberSourceLoad g P n) := by
  apply compressedCoerciveSolution_conjugation
  intro w
  exact (highFiberSourceLoad_conjugation g P n w).symm

theorem compressedSingularSolution_reflection {g lam : ℝ} {P : Fock.Momentum} {n : ℕ}
    {i : Option Analysis.PositiveCutoff} (d : CompressedCoercivity g lam P n i)
    (d' : CompressedCoercivity g lam (-P) n i) :
    highEnergyReflection P n (compressedCoerciveSolution d (highFiberSourceLoad g P n)) =
      compressedCoerciveSolution d' (highFiberSourceLoad g (-P) n) := by
  apply compressedCoerciveSolution_reflection
  intro w
  have h := highFiberSourceLoad_reflection g P n (highEnergyReflectionInv P n w)
  rw [highEnergyReflection_apply_inverse] at h
  exact h

end WeakCoupling.Symmetry
