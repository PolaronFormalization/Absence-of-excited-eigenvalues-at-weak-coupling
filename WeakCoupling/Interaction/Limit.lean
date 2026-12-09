module

public import WeakCoupling.Interaction.UniformData
public import WeakCoupling.Interaction.Transport

/-!
# Limit

The cutoff interactions converge in bounded-form norm. Their limit is Hermitian,
independent of the choice of energy-space coordinates, and satisfies the Lieb–Yamazaki
bounds.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open Filter
open scoped Topology
namespace WeakCoupling.Interaction

def form (g : ℝ) (P : Fock.Momentum) : MathPhys.BoundedForm (EnergySpace P) :=
  Analysis.uniformLimitForm (fiberUniformData g P)

theorem uniformCutoffForm_eq (g : ℝ) (P : Fock.Momentum) (Λ : Analysis.PositiveCutoff) :
    Analysis.uniformBoundedForm (fiberUniformData g P) Λ =
      cutoffForm g Λ.val Λ.property P := by
  ext w u
  exact Analysis.uniformBoundedForm_source (fiberUniformData g P) Λ w u

theorem cutoffForm_tendsto (g : ℝ) (P : Fock.Momentum) :
    Tendsto (fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ.val Λ.property P)
      atTop (𝓝 (form g P)) := by
  have h := Analysis.uniformLimitForm_tendsto (fiberUniformData g P)
  have he : Analysis.uniformBoundedForm (fiberUniformData g P) =
      fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ.val Λ.property P :=
    funext (uniformCutoffForm_eq g P)
  rw [he] at h
  exact h

theorem form_hermitian (g : ℝ) (P : Fock.Momentum) (w u : EnergySpace P) :
    form g P w u = star (form g P u w) :=
  Analysis.uniformLimitForm_hermitian (fiberUniformData g P) w u

theorem cutoffForm_limit_error (g R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (hRΛ : R ≤ Λ) (P : Fock.Momentum) :
    ‖cutoffForm g Λ hΛ P - form g P‖ ≤ cutoffTailError g R := by
  have h := Analysis.uniformLimitForm_error (fiberUniformData g P) R hR ⟨Λ,hΛ⟩ hRΛ
  rw [uniformCutoffForm_eq] at h
  exact h

theorem form_unique (g : ℝ) (P : Fock.Momentum)
    (b : MathPhys.BoundedForm (EnergySpace P))
    (hb : Tendsto (fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ.val Λ.property P)
      atTop (𝓝 b)) : b = form g P :=
  tendsto_nhds_unique hb (cutoffForm_tendsto g P)

theorem form_change (g : ℝ) (P Q : Fock.Momentum) (w u : EnergySpace Q) :
    form g P (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u) =
      form g Q w u := by
  have hP := Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g P)
    (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u)
  have hQ := Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g Q) w u
  have he : (fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ.val Λ.property P
      (Energy.coordinateChange P Q w) (Energy.coordinateChange P Q u)) =
      (fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ.val Λ.property Q w u) :=
    funext (fun Λ => cutoffForm_change g Λ.val Λ.property P Q w u)
  rw [he] at hP
  exact tendsto_nhds_unique hP hQ

theorem liebYamazaki_singular (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (theta : ℝ) (ht : 0 < theta) :
    ‖form g P u u‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P u) +
      LiebYamazaki.remainderConstant * (g^2/theta + g^4/theta^3) * ‖Energy.embedding P u‖^2 :=
  le_of_tendsto ((Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g P) u u).norm)
    (Eventually.of_forall (fun Λ => LiebYamazaki.cutoff_bound g Λ.val Λ.property P u theta ht))

theorem liebYamazaki_singular_small (g : ℝ) (P : Fock.Momentum) (u : EnergySpace P)
    (theta : ℝ) (ht : 0 < theta) (hg : |g| ≤ theta) :
    ‖form g P u u‖ ≤ theta * Energy.freeEnergy P (Energy.embedding P u) +
      (2*LiebYamazaki.remainderConstant*g^2/theta) * ‖Energy.embedding P u‖^2 :=
  le_of_tendsto ((Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g P) u u).norm)
    (Eventually.of_forall (fun Λ => LiebYamazaki.cutoff_bound_small g Λ.val Λ.property P u theta ht hg))

end WeakCoupling.Interaction
