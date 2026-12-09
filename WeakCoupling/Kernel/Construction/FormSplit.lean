module

public import WeakCoupling.Kernel.Construction.CorrectionIntegral
public import WeakCoupling.Kernel.Construction.FormKernelIntegrability
public import WeakCoupling.Kernel.Construction.BoundsDiagonalContinuity

/-!
# Splitting the cutoff correction integral

Fubini's theorem and absolute integrability split the cutoff correction into a diagonal source contribution and a double integral of the scalar kernel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

theorem cutoffCorrection_split_integrals (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (P : Fock.Momentum) (hP : ‖P‖ ≤ 1/4) (Λ : Analysis.PositiveCutoff)
    (f h : Energy.OneParticleSpace P) :
    let F := Energy.oneParticleEmbedding P f
    let H := Energy.oneParticleEmbedding P h
    Integrable (fun k => (starRingEnd ℂ) (F k)*cutoffThresholdDiagonal e he g hg hs Λ (k-P)*H k) volume ∧
    Integrable (fun x : Fock.Momentum × Fock.Momentum => (starRingEnd ℂ) (F x.1) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ) *
      cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ) * H x.2)
      (volume.prod volume) ∧
    ⟪(Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) F : Fock.Space),
      Cutoff.Inverse.x e he Λ g hg hs P
        (Fock.Coupling.oneToHigh (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) H : Fock.Space)⟫_ℂ =
      (∫ k, (starRingEnd ℂ) (F k)*cutoffThresholdDiagonal e he g hg hs Λ (k-P)*H k) +
      ∫ x : Fock.Momentum × Fock.Momentum, (starRingEnd ℂ) (F x.1) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ) *
        cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ) * H x.2 := by
  intro F H
  let S := fun x : Fock.Momentum × Fock.Momentum => (starRingEnd ℂ) (F x.1) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.1 : ℂ) *
    cutoffThresholdKernelJ e he g hg hs Λ P (x.1-P) (x.2-P) * (Froehlich.Signed.cutoffFormFactor g Λ.val x.2 : ℂ) * H x.2
  have hS : Integrable S (volume.prod volume) := cutoffThresholdKernelJ_form_integrable e he g hg hs P hP Λ f h
  have hD := cutoffThresholdDiagonal_shift_integrable e he g hg hs Λ P F H
  refine ⟨hD,hS,?_⟩
  have hiter (k : Fock.Momentum) : (starRingEnd ℂ) (F k) * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
      (∫ l, H l * (Froehlich.Signed.cutoffFormFactor g Λ.val l : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P (k-P) (l-P)) =
        ∫ l, S (k,l) := by
    calc
      _ = ∫ l, ((starRingEnd ℂ) (F k) * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ)) *
          (H l * (Froehlich.Signed.cutoffFormFactor g Λ.val l : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P (k-P) (l-P)) :=
        (integral_const_mul _ _).symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun l => by dsimp only [S]; ring))
  have hrow := (cutoffCorrection_integrated_row e he g hg hs Λ P F H).2
  calc
    _ = ∫ k, (starRingEnd ℂ) (F k) * H k *
        ⟪Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property),
          Cutoff.Inverse.y e (k-P) he Λ g hg hs
            (Fock.oneParticleInclusion (Interaction.cutoffFormFactorL2 g Λ.val Λ.property))⟫_ℂ +
      (starRingEnd ℂ) (F k) * (Froehlich.Signed.cutoffFormFactor g Λ.val k : ℂ) *
        (∫ l, H l * (Froehlich.Signed.cutoffFormFactor g Λ.val l : ℂ) * cutoffThresholdKernelJ e he g hg hs Λ P (k-P) (l-P)) := hrow
    _ = ∫ k, (starRingEnd ℂ) (F k)*cutoffThresholdDiagonal e he g hg hs Λ (k-P)*H k + ∫ l, S (k,l) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k => by
        dsimp only
        rw [←cutoffThresholdDiagonal_hilbert e he g hg hs Λ (k-P),hiter]
        ring
    _ = _ := by
      rw [integral_add hD hS.integral_prod_left,←integral_prod S hS]
      rfl

end WeakCoupling.Kernel.Construction
