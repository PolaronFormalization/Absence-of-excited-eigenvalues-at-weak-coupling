module

public import WeakCoupling.Fock.Core.Basic
public import WeakCoupling.Fock.Field.Domain

/-!
# Creation and annihilation preserve the core

Annihilation preserves finite particle support and bounded individual momenta. Creation
with bounded momentum support preserves the same core after increasing the particle and
momentum cutoffs.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Core

theorem kernelRepresentative_physical (n : ℕ) (u : Fock.Sector n) :
    Fock.kernelFixedInclusion n (Fock.ordinarySectorKernel n u) =
      Energy.physicalSector n u := by
  cases n <;> rfl

theorem ae_coordinate_deleted (n : ℕ) (j : Fin (n+1))
    {p : Fock.Momentum → Prop} {q : Fock.Configuration n → Prop}
    (hp : ∀ᵐ k ∂(volume : Measure Fock.Momentum), p k)
    (hq : ∀ᵐ k ∂Fock.sectorMeasure n, q k) :
    ∀ᵐ k ∂Fock.sectorMeasure (n+1), p (k j) ∧ q (fun i => k (j.succAbove i)) := by
  have hp' := (Fock.splitCoordinates_preserving n j).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Fock.Momentum))
      (ν := Fock.sectorMeasure n)).ae hp)
  have hq' := (Fock.splitCoordinates_preserving n j).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Fock.Momentum))
      (ν := Fock.sectorMeasure n)).ae hq)
  simpa only [Fock.splitCoordinates_apply] using hp'.and hq'

theorem configurationBall_of_coordinate_deleted (n : ℕ) (j : Fin (n+1))
    (k : Fock.Configuration (n+1)) (R S : ℝ)
    (hj : ‖k j‖ ≤ S) (hrest : (fun i => k (j.succAbove i)) ∈ configurationBall n R) :
    k ∈ configurationBall (n+1) (max R S) := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l,rfl⟩
  · exact hj.trans (le_max_right _ _)
  · exact (hrest l).trans (le_max_left _ _)

theorem sectorCreation_bounded_support (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector n) (R S : ℝ)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), S < ‖k‖ → f k = 0)
    (hu : ∀ᵐ k ∂Fock.sectorMeasure n,
      k ∉ configurationBall n R → Energy.physicalSector n u k = 0) :
    ∀ᵐ k ∂Fock.sectorMeasure (n+1),
      k ∉ configurationBall (n+1) (max R S) →
        Energy.physicalSector (n+1)
          (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n u) k = 0 := by
  classical
  have hslots := ae_all_iff.mpr (fun j : Fin (n+1) => ae_coordinate_deleted n j hf hu)
  filter_upwards [Fock.smearedCreationSector_ae f n u, hslots] with k hk hs
  intro hout
  change Fock.sectorInclusion n
    (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n u) k = 0
  rw [hk]
  suffices hz : (∑ j : Fin (n+1), f (k j) *
      (Fock.ordinarySectorKernel n u : Fock.AmbientSector n)
        (fun i => k (j.succAbove i))) = 0 by rw [hz, mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : S < ‖k j‖
  · rw [(hs j).1 hj, zero_mul]
  · have hrest : (fun i => k (j.succAbove i)) ∉ configurationBall n R := by
      intro hrest
      exact hout (configurationBall_of_coordinate_deleted n j k R S (le_of_not_gt hj) hrest)
    have hz := (hs j).2 hrest
    have he := kernelRepresentative_physical n u
    have he' := congrArg (fun v : Fock.AmbientSector n => v (fun i => k (j.succAbove i))) he
    have hz' : (Fock.ordinarySectorKernel n u : Fock.AmbientSector n)
        (fun i => k (j.succAbove i)) = 0 := he'.trans hz
    rw [hz', mul_zero]

theorem sectorCutoff_fixed_iff (R : ℝ) (n : ℕ) (u : Fock.Sector n) :
    sectorCutoff R n u = u ↔
      ∀ᵐ k ∂Fock.sectorMeasure n,
        k ∉ configurationBall n R → Energy.physicalSector n u k = 0 := by
  constructor
  · intro he
    have h := sectorCutoff_ae R n u
    rw [he] at h
    filter_upwards [h] with k hk
    intro hout
    have hi : configurationIndicator n R k = 0 := by simp [configurationIndicator, hout]
    rw [hi, zero_smul] at hk
    exact hk.symm
  · intro hs
    apply (Energy.physicalSector n).injective
    apply Lp.ext
    filter_upwards [sectorCutoff_ae R n u, hs] with k hk hs
    by_cases hm : k ∈ configurationBall n R
    · have hi : configurationIndicator n R k = 1 := by simp [configurationIndicator, hm]
      simpa only [hi, one_smul] using hk.symm
    · have hi : configurationIndicator n R k = 0 := by simp [configurationIndicator, hm]
      rw [hi, zero_smul] at hk
      exact hk.symm.trans (hs hm).symm

theorem sectorCurrying_bounded_support (n : ℕ) (u : Fock.Sector (n+1)) (R : ℝ)
    (hu : ∀ᵐ K ∂Fock.sectorMeasure (n+1),
      K ∉ configurationBall (n+1) R → Energy.physicalSector (n+1) u K = 0) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ᵐ K ∂Fock.sectorMeasure n,
      K ∉ configurationBall n R → Energy.physicalSector n (Fock.Currying.curry n u k) K = 0 := by
  have hp := Measure.ae_ae_of_ae_prod
    ((Fock.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hu)
  filter_upwards [hp, Fock.Currying.curry_sections n u] with k hk hs
  filter_upwards [hk, hs] with K hK hsection
  intro hout
  have hinsert : (Fock.splitCoordinates n 0).symm (k,K) ∉ configurationBall (n+1) R := by
    intro hi
    apply hout
    intro i
    have hh := hi ((0 : Fin (n+1)).succAbove i)
    rwa [Fock.insertCoordinate_succAbove] at hh
  have hz := hK hinsert
  have he := congrArg (fun v : Fock.AmbientSector n => v K) (kernelRepresentative_physical n (Fock.Currying.curry n u k))
  exact he.symm.trans (hsection.trans hz)

theorem contraction_bounded_support (f : Fock.OneParticleSpace) (n : ℕ)
    (q : Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum)) (R : ℝ)
    (hq : ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∀ᵐ K ∂Fock.sectorMeasure n,
      K ∉ configurationBall n R → Energy.physicalSector n (q k) K = 0) :
    ∀ᵐ K ∂Fock.sectorMeasure n,
      K ∉ configurationBall n R → Energy.physicalSector n (Analysis.L2.contraction volume f q) K = 0 := by
  have hfix : Analysis.L2.amplify volume (sectorCutoff R n) q = q := by
    apply Lp.ext
    filter_upwards [Analysis.L2.amplify_ae volume (sectorCutoff R n) q, hq] with k hk hs
    exact hk.trans ((sectorCutoff_fixed_iff R n (q k)).mpr hs)
  apply (sectorCutoff_fixed_iff R n _).mp
  have he := Fock.Field.contraction_natural volume (sectorCutoff R n) f q
  rw [hfix] at he
  exact he

theorem sectorAnnihilation_bounded_support (f : Fock.OneParticleSpace) (n : ℕ)
    (u : Fock.Sector (n+1)) (R : ℝ)
    (hu : ∀ᵐ K ∂Fock.sectorMeasure (n+1),
      K ∉ configurationBall (n+1) R → Energy.physicalSector (n+1) u K = 0) :
    ∀ᵐ K ∂Fock.sectorMeasure n,
      K ∉ configurationBall n R → Energy.physicalSector n
        (Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n u) K = 0 := by
  rw [Fock.Field.ordinarySectorAnnihilation_contraction]
  apply contraction_bounded_support
  filter_upwards [sectorCurrying_bounded_support n u R hu,
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ) (Fock.Currying.curry n u)] with k hk hs
  filter_upwards [hk,
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ) (Energy.physicalSector n (Fock.Currying.curry n u k))] with K hK hsmul
  intro hout
  simp only [Pi.smul_apply] at hs hsmul
  rw [hs, map_smul, hsmul, hK hout, smul_zero]

theorem creationRestriction_core_succ (f : Fock.OneParticleSpace) (u : domain) (n : ℕ) :
    Fock.Field.creationRestriction f (numberLift u) (n+1) =
      Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        ((u : Fock.Space) n) := by
  rw [Fock.Field.creationRestriction_apply, Fock.smearedCreation_succ]
  change Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
    (Fock.numberFormEmbedding (numberLift u) n) = _
  rw [numberLift_embedding]

theorem annihilationRestriction_core_apply (f : Fock.OneParticleSpace) (u : domain) (n : ℕ) :
    Fock.Field.annihilationRestriction f (numberLift u) n =
      Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
        ((u : Fock.Space) (n+1)) := by
  rw [Fock.Field.annihilationRestriction_apply, Fock.smearedAnnihilation_apply]
  change Fock.sectorAnnihilation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel f) n
    (Fock.numberFormEmbedding (numberLift u) (n+1)) = _
  rw [numberLift_embedding]

theorem annihilation_mem (f : Fock.OneParticleSpace) (u : domain) :
    Fock.Field.annihilationRestriction f (numberLift u) ∈ domain := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := domain_support u
  apply domain_mem_of_support M R hM hR
  · intro n hn
    rw [annihilationRestriction_core_apply, hfinite (n+1) (by omega), map_zero]
  · intro n
    rw [annihilationRestriction_core_apply]
    exact sectorAnnihilation_bounded_support f n _ R (hsupport (n+1))

theorem creation_mem (f : Fock.OneParticleSpace) (u : domain)
    (S : ℕ) (_hS : 1 ≤ S)
    (hf : ∀ᵐ k ∂(volume : Measure Fock.Momentum), (S : ℝ) < ‖k‖ → f k = 0) :
    Fock.Field.creationRestriction f (numberLift u) ∈ domain := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := domain_support u
  apply domain_mem_of_support (M+1) (max R S) (by omega) (hR.trans (le_max_left _ _))
  · intro n hn
    cases n with
    | zero => omega
    | succ n => rw [creationRestriction_core_succ, hfinite n (by omega), map_zero]
  · intro n
    cases n with
    | zero =>
      have hz : Fock.Field.creationRestriction f (numberLift u) 0 = 0 := by
        rw [Fock.Field.creationRestriction_apply, Fock.smearedCreation_zero]
      rw [hz, map_zero]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure 0)] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk
    | succ n =>
      rw [creationRestriction_core_succ]
      simpa only [Nat.cast_max] using sectorCreation_bounded_support f n _ (R : ℝ) (S : ℝ) hf (hsupport n)

end WeakCoupling.Fock.Core
