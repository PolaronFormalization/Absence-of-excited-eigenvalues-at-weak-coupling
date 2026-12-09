module

public import WeakCoupling.Symmetry.SectorMaps
public import WeakCoupling.Symmetry.IndexedForms
public import WeakCoupling.Hamiltonian.Compression

/-!
# Compressed Forms

Symmetry of the indexed compressed forms and their weak equations.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem highEnergyConjugation_involutive (P : Fock.Momentum) (n : ℕ) :
    Function.Involutive (highEnergyConjugation P n) := by
  intro u
  apply Subtype.ext
  exact energyConjugation_involutive P (u : EnergySpace P)

def highEnergyReflectionInv (P : Fock.Momentum) (n : ℕ) (w : Hamiltonian.HighEnergySpace (-P) n) : Hamiltonian.HighEnergySpace P n :=
  ⟨(energyReflection P).symm w, by
    apply (Hamiltonian.highEnergy_mem_iff P n _).mpr
    apply (energyReflection P).injective
    rw [energyReflection_highProjection]
    simp only [LinearIsometryEquiv.apply_symm_apply]
    exact (Hamiltonian.highEnergy_mem_iff (-P) n (w : EnergySpace (-P))).mp w.property⟩

theorem highEnergyReflection_apply_inverse (P : Fock.Momentum) (n : ℕ) (w : Hamiltonian.HighEnergySpace (-P) n) :
    highEnergyReflection P n (highEnergyReflectionInv P n w) = w := by
  apply Subtype.ext
  exact (energyReflection P).apply_symm_apply (w : EnergySpace (-P))

theorem compressedShiftedForm_conjugation (g lam : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (w u : Hamiltonian.HighEnergySpace P n) :
    (Hamiltonian.compressedForm g P n i).form (highEnergyConjugation P n w) (highEnergyConjugation P n u) -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n (highEnergyConjugation P n w),
        Hamiltonian.highEnergyEmbedding P n (highEnergyConjugation P n u)⟫_ℂ =
      (starRingEnd ℂ) ((Hamiltonian.compressedForm g P n i).form w u -
        (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n u⟫_ℂ) := by
  exact indexedShiftedFiberForm_conjugation g lam P i (w : EnergySpace P) (u : EnergySpace P)

theorem compressedShiftedForm_reflection (g lam : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (w u : Hamiltonian.HighEnergySpace P n) :
    (Hamiltonian.compressedForm g (-P) n i).form (highEnergyReflection P n w) (highEnergyReflection P n u) -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-P) n (highEnergyReflection P n w),
        Hamiltonian.highEnergyEmbedding (-P) n (highEnergyReflection P n u)⟫_ℂ =
      (Hamiltonian.compressedForm g P n i).form w u -
        (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n u⟫_ℂ := by
  exact indexedShiftedFiberForm_reflection g lam P i (w : EnergySpace P) (u : EnergySpace P)

theorem compressedWeak_conjugation (g lam : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n))
    (x : Hamiltonian.HighEnergySpace P n)
    (hx : ∀ w, (Hamiltonian.compressedForm g P n i).form w x -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n x⟫_ℂ = F w) :
    ∀ w, (Hamiltonian.compressedForm g P n i).form w (highEnergyConjugation P n x) -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n (highEnergyConjugation P n x)⟫_ℂ =
        (starRingEnd ℂ) (F (highEnergyConjugation P n w)) := by
  intro w
  have h := compressedShiftedForm_conjugation g lam P n i (highEnergyConjugation P n w) x
  rw [highEnergyConjugation_involutive P n w,hx] at h
  exact h

theorem compressedWeak_reflection (g lam : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) (F : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n))
    (x : Hamiltonian.HighEnergySpace P n)
    (hx : ∀ w, (Hamiltonian.compressedForm g P n i).form w x -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P n w,Hamiltonian.highEnergyEmbedding P n x⟫_ℂ = F w) :
    ∀ w : Hamiltonian.HighEnergySpace (-P) n,
      (Hamiltonian.compressedForm g (-P) n i).form w (highEnergyReflection P n x) -
        (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding (-P) n w,Hamiltonian.highEnergyEmbedding (-P) n (highEnergyReflection P n x)⟫_ℂ =
          F (highEnergyReflectionInv P n w) := by
  intro w
  have h := compressedShiftedForm_reflection g lam P n i (highEnergyReflectionInv P n w) x
  rw [highEnergyReflection_apply_inverse,hx] at h
  exact h

end WeakCoupling.Symmetry
