module

public import WeakCoupling.Cutoff.Convergence.FormConvergence
public import WeakCoupling.Cutoff.Convergence.PhysicalResolvent
public import WeakCoupling.Cutoff.Convergence.InversePairs
public import WeakCoupling.Cutoff.Convergence.SchurCorrections

/-!
# Uniform cutoff convergence of the reduction

The common-space form, inverse, physical-resolvent, and Schur-correction conclusions are
collected in a single statement. Uniform convergence on momentum balls is extended to
arbitrary bounded momentum sets.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace WeakCoupling.Cutoff.Convergence

variable (e : ℝ) (P0 : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

theorem schurCorrection_uniform_on_bounded (K : Set Fock.Momentum) (hK : Bornology.IsBounded K) :
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun P : Fock.Momentum => schurCorrection e P0 P he g hg hsmall Λ)
      (fun P : Fock.Momentum => singularSchurCorrection e P0 P he g hg hsmall) atTop K := by
  obtain ⟨R,hR,hsub⟩ := hK.subset_closedBall_lt 0 P0
  apply (schurCorrection_uniform_on_ball e P0 he g hg hsmall R hR.le).mono
  intro P hP
  change ‖P-P0‖ ≤ R
  simpa only [Metric.mem_closedBall,dist_eq_norm] using hsub hP

def UniformLimit : Prop :=
  (∀ (n : ℕ) (hn : n ≤ 2) (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => formOperator n e p0 p hn he g Λ)
      (fun p : Fock.Momentum => singularFormOperator n e p0 p hn he g) atTop K ∧
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ)
      (fun p : Fock.Momentum => Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall) atTop K ∧
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => Cutoff.Inverse.resolvent n e p he Λ g hg hsmall)
      (fun p : Fock.Momentum => Resolvent.Auxiliary.resolvent n e p he g hg hsmall) atTop K) ∧
  (∀ (n : ℕ) (hn : n ≤ 2) (p0 p : Fock.Momentum) (Λ : Analysis.PositiveCutoff),
    (Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ*formOperator n e p0 p hn he g Λ=1 ∧
      formOperator n e p0 p hn he g Λ*Cutoff.Inverse.referenceInverse n e p0 p hn he g hg hsmall Λ=1) ∧
    (Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall*singularFormOperator n e p0 p hn he g=1 ∧
      singularFormOperator n e p0 p hn he g*Cutoff.Inverse.singularReferenceInverse n e p0 p hn he g hg hsmall=1)) ∧
  (∀ (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum =>
        Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) 1 (Cutoff.Inverse.groundSourceSolution e p he g hg hsmall Λ))
      (fun p : Fock.Momentum => Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall)) atTop K) ∧
  (∀ (p0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun p : Fock.Momentum => Cutoff.Inverse.energyAnnihilation p0 1
        (Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) 1 (Cutoff.Inverse.groundSourceSolution e p he g hg hsmall Λ)))
      (fun p : Fock.Momentum => Cutoff.Inverse.energyAnnihilation p0 1
        (Cutoff.Inverse.highEnergyCoordinateChange (-p0) (-p) 1 (Resolvent.Auxiliary.groundSourceEnergy e p he g hg hsmall))) atTop K) ∧
  (∀ (P0 : Fock.Momentum) (K : Set Fock.Momentum), Bornology.IsBounded K →
    TendstoUniformlyOn
      (fun Λ : Analysis.PositiveCutoff => fun P : Fock.Momentum => schurCorrection e P0 P he g hg hsmall Λ)
      (fun P : Fock.Momentum => singularSchurCorrection e P0 P he g hg hsmall) atTop K)

theorem convergence_at_energy : UniformLimit e he g hg hsmall := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n hn p0 K hK
    exact ⟨formOperator_uniform_on n e p0 hn he g K,
      Cutoff.Inverse.referenceInverse_uniform_on_bounded n e p0 hn he g hg hsmall K hK,
      resolvent_uniform_on_bounded n e p0 hn he g hg hsmall K hK⟩
  · intro n hn p0 p Λ
    exact ⟨formOperator_inverse_pair n e p0 p hn he g hg hsmall Λ,
      singularFormOperator_inverse_pair n e p0 p hn he g hg hsmall⟩
  · intro p0 K hK
    simpa only [←Cutoff.Inverse.referenceGroundSource_eq,←Cutoff.Inverse.singularReferenceGroundSource_eq] using
      Cutoff.Inverse.referenceSourceSolution_uniform_on_bounded 1 e p0 (by norm_num) he g hg hsmall K hK
  · intro p0 K hK
    simpa only [←Cutoff.Inverse.referenceGroundSource_eq,←Cutoff.Inverse.singularReferenceGroundSource_eq] using
      Cutoff.Inverse.referenceAnnihilation_uniform_on_bounded 1 e p0 (by norm_num) he g hg hsmall K hK
  · intro P0 K hK
    exact schurCorrection_uniform_on_bounded e P0 he g hg hsmall K hK

theorem convergence : ∃ s : ℝ, 0 < s ∧ ∀ g : ℝ, |g| < s →
    ∃ he : LinearPMap.groundEnergy (hamiltonian g 0) ∈ Set.Icc (-1/4 : ℝ) 0,
    ∃ hg : |g| ≤ 1, ∃ hsmall : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2,
      UniformLimit (LinearPMap.groundEnergy (hamiltonian g 0)) he g hg hsmall := by
  obtain ⟨s,hs,hground⟩ := Resolvent.Auxiliary.selfEnergy_zero_groundEnergy
  refine ⟨s,hs,?_⟩
  intro g hg
  obtain ⟨he,hg1,hsmall,_⟩ := hground g hg
  exact ⟨he,hg1,hsmall,convergence_at_energy _ he g hg1 hsmall⟩

end WeakCoupling.Cutoff.Convergence
