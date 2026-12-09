module

public import WeakCoupling.Cutoff.Inverse.CommonEnergy
public import WeakCoupling.Energy.Source

/-!
# Cutoff and singular source functionals

The source functional is restricted to the high-energy space and transported to a fixed
reference space. Its cutoff approximation converges in dual norm with the explicit
ultraviolet-tail estimate.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

def sourceLoad (g : ℝ) (P : Fock.Momentum) (n : ℕ) (Λ : ℝ) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n) :=
  (Energy.cutoffSourceLoad g P Λ).comp (Hamiltonian.HighEnergySpace P n).subtypeL

def singularSourceLoad (g : ℝ) (P : Fock.Momentum) (n : ℕ) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n) :=
  (Energy.sourceLoad g P).comp (Hamiltonian.HighEnergySpace P n).subtypeL

theorem sourceLoad_error (g R Λ : ℝ) (P : Fock.Momentum) (n : ℕ)
    (hP : ‖P‖ ≤ R) (hΛ : max 1 (2*R) ≤ Λ) :
    ‖sourceLoad g P n Λ - singularSourceLoad g P n‖ ≤
      Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ := by
  have hrestrict : ‖sourceLoad g P n Λ - singularSourceLoad g P n‖ ≤
      ‖Energy.cutoffSourceLoad g P Λ - Energy.sourceLoad g P‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(Energy.cutoffSourceLoad g P Λ - Energy.sourceLoad g P) (u : EnergySpace P)‖ ≤ _
    exact (Energy.cutoffSourceLoad g P Λ - Energy.sourceLoad g P).le_opNorm u
  exact hrestrict.trans (Energy.cutoffSourceLoad_error g R Λ P hP hΛ)

def referenceSourceLoad (g : ℝ) (p0 p : Fock.Momentum) (n : ℕ) (Λ : ℝ) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p0) n) :=
  (sourceLoad g (-p) n Λ).comp (highEnergyCoordinateChange (-p) (-p0) n)

def singularReferenceSourceLoad (g : ℝ) (p0 p : Fock.Momentum) (n : ℕ) :
    Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace (-p0) n) :=
  (singularSourceLoad g (-p) n).comp (highEnergyCoordinateChange (-p) (-p0) n)

theorem referenceSourceLoad_error (g R Λ : ℝ) (p0 p : Fock.Momentum) (n : ℕ)
    (hp : ‖p‖ ≤ R) (hΛ : max 1 (2*R) ≤ Λ) :
    ‖referenceSourceLoad g p0 p n Λ - singularReferenceSourceLoad g p0 p n‖ ≤
      (Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ) *
        Energy.momentumChangeConstant (-p) (-p0) := by
  let D := sourceLoad g (-p) n Λ - singularSourceLoad g (-p) n
  let B := highEnergyCoordinateChange (-p) (-p0) n
  have hid : referenceSourceLoad g p0 p n Λ - singularReferenceSourceLoad g p0 p n = D.comp B := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  rw [hid]
  calc
    _ ≤ ‖D‖*‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ)*‖B‖ :=
      mul_le_mul_of_nonneg_right (sourceLoad_error g R Λ (-p) n
        (by simpa only [norm_neg] using hp) hΛ) (norm_nonneg B)
    _ ≤ _ := mul_le_mul_of_nonneg_left (highEnergyCoordinateChange_norm_le (-p) (-p0) n)
      (by positivity)

end WeakCoupling.Cutoff.Inverse
