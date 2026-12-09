module

public import WeakCoupling.Spectrum.Free.Reciprocal
public import WeakCoupling.Hamiltonian.Free
public import WeakCoupling.Analysis.Spectral.Basic
public import WeakCoupling.Interaction.Vacuum

/-!
# Vacuum

The free vacuum is an eigenvector in the full operator domain.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open MeasureTheory
namespace WeakCoupling.Spectrum.Free

theorem freeFiberOperator_vacuum_graph (P : Fock.Momentum) :
    (Fock.vacuum, (‖P‖^2 : ℂ) • Fock.vacuum) ∈ (Energy.freeOperator P).graph := by
  apply (Energy.Domains.freeOperator_graph_ae_iff P _ _).mpr
  intro n
  have hs : Energy.physicalSector n ((((‖P‖^2 : ℝ) : ℂ) • Fock.vacuum) n) =
      (((‖P‖^2 : ℝ) : ℂ)) • Energy.physicalSector n (Fock.vacuum n) := by
    exact (Energy.physicalSector n).map_smul (((‖P‖^2 : ℝ) : ℂ)) (Fock.vacuum n)
  have hcast : (‖P‖^2 : ℂ) = ((‖P‖^2 : ℝ) : ℂ) := by norm_cast
  rw [hcast,hs]
  cases n with
  | zero =>
    filter_upwards [Lp.coeFn_smul (((‖P‖^2 : ℝ) : ℂ))
      (Energy.physicalSector 0 (Fock.vacuum 0))] with k hk
    simpa only [freeSymbol_zero,Pi.smul_apply] using hk.symm
  | succ n =>
    rw [Fock.vacuum_succ,map_zero,smul_zero]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure (n+1))] with k hk
    rw [hk]
    simp only [Pi.zero_apply,smul_zero]
theorem fiberHamiltonian_zero_vacuum (P : Fock.Momentum) :
    LinearPMap.HasEigenvalue (hamiltonian 0 P) (‖P‖^2) := by
  rw [Hamiltonian.zero_coupling]
  have hg := freeFiberOperator_vacuum_graph P
  refine ⟨⟨Fock.vacuum,(Energy.freeOperator P).mem_domain_of_mem_graph hg⟩, ?_, ?_⟩
  · intro hz
    change Fock.vacuum = 0 at hz
    have hn := Fock.vacuum_norm
    rw [hz,norm_zero] at hn
    norm_num at hn
  · simpa only [Complex.ofReal_pow] using
      (((Energy.freeOperator P).image_iff ((Energy.freeOperator P).mem_domain_of_mem_graph hg)).mpr hg).symm

end WeakCoupling.Spectrum.Free
