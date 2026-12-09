module

public import WeakCoupling.Symmetry.CompressedForms
public import WeakCoupling.Energy.Source
public import WeakCoupling.Symmetry.Annihilation
public import WeakCoupling.Fock.Coupling.NumberPairing

/-!
# Source Loads

Conjugation and reflection covariance of the singular loads, defined through absolutely
convergent weighted pairings.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Symmetry

theorem extraction_physical_representative (u : Fock.Space) :
    (Energy.physicalSector 1 (u 1) : Fock.Configuration 1 → ℂ) =ᵐ[Fock.sectorMeasure 1]
      (fun K => Fock.oneParticleExtraction u (K 0)) := by
  exact Fock.Coupling.oneParticleExtraction_representative_ae u

theorem extraction_conjugation_ae (u : Fock.Space) :
    Fock.oneParticleExtraction (Energy.Domains.conjugation u) =ᵐ[volume]
      (fun k => (starRingEnd ℂ) (Fock.oneParticleExtraction u k)) := by
  have hm : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm
      (volume : Measure Fock.Momentum) (Fock.sectorMeasure 1) :=
    (measurePreserving_funUnique (volume : Measure Fock.Momentum) (Fin 1)).symm _
  filter_upwards [hm.quasiMeasurePreserving.ae (extraction_physical_representative (Energy.Domains.conjugation u)),
    hm.quasiMeasurePreserving.ae (extraction_physical_representative u),
    hm.quasiMeasurePreserving.ae (Energy.Domains.conjugation_physical u 1)] with k hJ hu hc
  exact hJ.symm.trans (hc.trans (congrArg (starRingEnd ℂ) hu))

theorem extraction_reflection_ae (u : Fock.Space) :
    Fock.oneParticleExtraction (Energy.Domains.reflection u) =ᵐ[volume] (fun k => Fock.oneParticleExtraction u (-k)) := by
  have hm : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Fock.Momentum).symm
      (volume : Measure Fock.Momentum) (Fock.sectorMeasure 1) :=
    (measurePreserving_funUnique (volume : Measure Fock.Momentum) (Fin 1)).symm _
  have hu := (Energy.Domains.configurationNegation_preserving 1).quasiMeasurePreserving.ae
    (extraction_physical_representative u)
  filter_upwards [hm.quasiMeasurePreserving.ae (extraction_physical_representative (Energy.Domains.reflection u)),
    hm.quasiMeasurePreserving.ae hu,
    hm.quasiMeasurePreserving.ae (Energy.Domains.reflection_physical u 1)] with k hR hu hr
  exact hR.symm.trans (hr.trans hu)

theorem fiberSourceLoad_conjugation (g : ℝ) (P : Fock.Momentum) (w : EnergySpace P) :
    Energy.sourceLoad g P (energyConjugation P w) = (starRingEnd ℂ) (Energy.sourceLoad g P w) := by
  rw [Energy.sourceLoad_integral,energyConjugation_intertwines,Energy.sourceLoad_integral]
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [extraction_conjugation_ae (Energy.embedding P w)] with k hk
  change (starRingEnd ℂ) (Fock.oneParticleExtraction (Energy.Domains.conjugation (Energy.embedding P w)) k) *
      (Froehlich.Signed.formFactor g k : ℂ) = (starRingEnd ℂ)
        ((starRingEnd ℂ) (Fock.oneParticleExtraction (Energy.embedding P w) k) * (Froehlich.Signed.formFactor g k : ℂ))
  rw [hk]
  simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]

theorem fiberSourceLoad_conjugation_for_weak (g : ℝ) (P : Fock.Momentum) (w : EnergySpace P) :
    (starRingEnd ℂ) (Energy.sourceLoad g P (energyConjugation P w)) = Energy.sourceLoad g P w := by
  rw [fiberSourceLoad_conjugation,starRingEnd_self_apply]

theorem fiberSourceLoad_reflection (g : ℝ) (P : Fock.Momentum) (w : EnergySpace P) :
    Energy.sourceLoad g (-P) (energyReflection P w) = Energy.sourceLoad g P w := by
  rw [Energy.sourceLoad_integral,energyReflection_intertwines,Energy.sourceLoad_integral]
  calc
    _ = ∫ k : Fock.Momentum, (starRingEnd ℂ) (Fock.oneParticleExtraction (Energy.embedding P w) (-k)) *
        (Froehlich.Signed.formFactor g (-k) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [extraction_reflection_ae (Energy.embedding P w)] with k hk
      rw [hk]
      simp only [Froehlich.Signed.formFactor,norm_neg]
    _ = _ := Analysis.Measure.space_negation_preserving.integral_comp
      (MeasurableEquiv.neg Fock.Momentum).measurableEmbedding
      (fun k => (starRingEnd ℂ) (Fock.oneParticleExtraction (Energy.embedding P w) k) * (Froehlich.Signed.formFactor g k : ℂ))

def highFiberSourceLoad (g : ℝ) (P : Fock.Momentum) (n : ℕ) : Analysis.Forms.ConjugateLoad (Hamiltonian.HighEnergySpace P n) :=
  (Energy.sourceLoad g P).comp (Hamiltonian.HighEnergySpace P n).subtypeL

theorem highFiberSourceLoad_conjugation (g : ℝ) (P : Fock.Momentum) (n : ℕ) (w : Hamiltonian.HighEnergySpace P n) :
    (starRingEnd ℂ) (highFiberSourceLoad g P n (highEnergyConjugation P n w)) = highFiberSourceLoad g P n w :=
  fiberSourceLoad_conjugation_for_weak g P (w : EnergySpace P)

theorem highFiberSourceLoad_reflection (g : ℝ) (P : Fock.Momentum) (n : ℕ) (w : Hamiltonian.HighEnergySpace P n) :
    highFiberSourceLoad g (-P) n (highEnergyReflection P n w) = highFiberSourceLoad g P n w :=
  fiberSourceLoad_reflection g P (w : EnergySpace P)

end WeakCoupling.Symmetry
