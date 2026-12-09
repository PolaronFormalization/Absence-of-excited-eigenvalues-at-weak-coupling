module

public import WeakCoupling.Cutoff.Domain.HighFreeDomainInclusion

/-!
# The high-sector free domain

The free operator preserves high particle sectors. Its domain restricted to those
sectors is included in the domain of the compressed cutoff Hamiltonian.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Cutoff.Domain

def HighFreePhysicalDomain (P : Fock.Momentum) (n : ℕ) : Submodule ℂ (Hamiltonian.HighSectorSpace n) :=
  (Energy.freeOperator P).domain.comap (Hamiltonian.HighSectorSpace n).subtype

theorem freeGraph_preserves_high (P : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighSectorSpace n) (f : Fock.Space)
    (hgraph : ((u : Fock.Space),f) ∈ (Energy.freeOperator P).graph) : f ∈ Hamiltonian.HighSectorSpace n := by
  apply (Hamiltonian.highSector_mem_iff n f).mpr
  apply lp.ext
  funext m
  rw [Fock.highSectorProjection_apply]
  split_ifs with hnm
  · rfl
  · have hu : (u : Fock.Space) m=0 := by
      have h := congrArg (fun v : Fock.Space => v m) ((Hamiltonian.highSector_mem_iff n u).mp u.property)
      rw [Fock.highSectorProjection_apply,ite_eq_right hnm] at h
      exact h.symm
    apply (Energy.physicalSector m).injective
    apply Lp.ext
    rw [map_zero]
    have hg := (Energy.Domains.freeOperator_graph_ae_iff P u f).mp hgraph m
    rw [hu,map_zero] at hg
    filter_upwards [hg,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Fock.sectorMeasure m)] with K hg hz
    simp only [hz,Pi.zero_apply,smul_zero] at hg
    exact hz.trans hg

theorem highFreeDomain_subset_domain (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) :
    HighFreePhysicalDomain P n ≤ (Hamiltonian.compressed g P n (some Λ)).domain := by
  intro u hu
  have hmem : (u : Fock.Space) ∈ (Energy.freeOperator P).domain := hu
  let f := Energy.freeOperator P ⟨u,hmem⟩
  have hgraph : ((u : Fock.Space),f) ∈ (Energy.freeOperator P).graph :=
    (Energy.freeOperator P).mem_graph ⟨u,hmem⟩
  let F : Hamiltonian.HighSectorSpace n := ⟨f,freeGraph_preserves_high P n u f hgraph⟩
  obtain ⟨x,hx,hcut⟩ := highFreeGraph_cutoffGraph g P n Λ u F hgraph
  exact (Hamiltonian.compressed g P n (some Λ)).mem_domain_of_mem_graph hcut

end WeakCoupling.Cutoff.Domain
