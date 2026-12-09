module

public import WeakCoupling.Cutoff.Inverse.SourceLoads
public import WeakCoupling.Resolvent.Regularity.SourceTransport

/-!
# Transport of the source under momentum changes

Changing energy coordinates preserves the physical cutoff source functional. The cutoff
and singular source loads therefore agree with their reference-space versions, and the
reference-space tail bound follows.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

theorem sourceLoad_coordinateChange (g Λ : ℝ) (P Q : Fock.Momentum) (u : EnergySpace Q) :
    Energy.cutoffSourceLoad g P Λ (Energy.coordinateChange P Q u) = Energy.cutoffSourceLoad g Q Λ u := by
  change Energy.fockWeightedSourceLoad P _ _ (Energy.coordinateChange P Q u) = Energy.fockWeightedSourceLoad Q _ _ u
  rw [Energy.fockWeightedSourceLoad_integral,Energy.fockWeightedSourceLoad_integral,Energy.coordinateChange_intertwines]

theorem referenceSourceLoad_eq (g : ℝ) (p0 p : Fock.Momentum) (n : ℕ) (Λ : ℝ) :
    referenceSourceLoad g p0 p n Λ = sourceLoad g (-p0) n Λ := by
  apply ContinuousLinearMap.ext
  intro u
  change Energy.cutoffSourceLoad g (-p) Λ
    (Energy.coordinateChange (-p) (-p0) (u : EnergySpace (-p0))) = Energy.cutoffSourceLoad g (-p0) Λ u
  exact sourceLoad_coordinateChange g Λ (-p) (-p0) u

theorem singularReferenceSourceLoad_eq (g : ℝ) (p0 p : Fock.Momentum) (n : ℕ) :
    singularReferenceSourceLoad g p0 p n = singularSourceLoad g (-p0) n := by
  apply ContinuousLinearMap.ext
  intro u
  change Energy.sourceLoad g (-p)
    (Energy.coordinateChange (-p) (-p0) (u : EnergySpace (-p0))) = Energy.sourceLoad g (-p0) u
  exact Resolvent.Regularity.fiberSourceLoad_coordinateChange g (-p) (-p0) u

theorem referenceSourceLoad_reference_error (g Λ : ℝ) (p0 p : Fock.Momentum) (n : ℕ)
    (hΛ : max 1 (2*‖p0‖) ≤ Λ) :
    ‖referenceSourceLoad g p0 p n Λ - singularReferenceSourceLoad g p0 p n‖ ≤
      Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ := by
  rw [referenceSourceLoad_eq,singularReferenceSourceLoad_eq]
  exact sourceLoad_error g ‖p0‖ Λ (-p0) n (by simp only [norm_neg]; exact le_rfl) hΛ

end WeakCoupling.Cutoff.Inverse
