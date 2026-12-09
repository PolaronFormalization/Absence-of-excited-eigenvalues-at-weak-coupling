module

public import WeakCoupling.Symmetry.Hamiltonian
public import WeakCoupling.Symmetry.IndexedForms

/-!
# Indexed Graph

Graph and domain equivalences for every cutoff/singular associated operator. The reverse
implications use only involutions.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem indexedHamiltonian_graph_weak_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u f : Fock.Space) :
    (u,f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph ↔
      ∃ x : EnergySpace P, Energy.embedding P x = u ∧
        ∀ w, (Hamiltonian.form g P i).form w x = ⟪Energy.embedding P w,f⟫_ℂ := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_graph_iff'.mp h
    refine ⟨MathPhys.CoerciveForm.formCoordinate (Hamiltonian.form g P i) a,?_,?_⟩
    · exact (MathPhys.CoerciveForm.formCoordinate_embedding _ a).trans (congrArg Prod.fst ha)
    · intro w
      exact (MathPhys.CoerciveForm.associatedOperator_form_identity _ a w).trans
        (congrArg (fun z : Fock.Space => ⟪Energy.embedding P w,z⟫_ℂ) (congrArg Prod.snd ha))
  · rintro ⟨x,hx,hw⟩
    obtain ⟨hm,hf⟩ := MathPhys.CoerciveForm.associatedOperator_domain_of_equation (Hamiltonian.form g P i) x f hw
    exact (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_graph_iff.mpr
      ⟨⟨Energy.embedding P x,hm⟩,hx,hf⟩

theorem indexedHamiltonian_graph_conjugation (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u f : Fock.Space)
    (h : (u,f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph) :
    (Energy.Domains.conjugation u,Energy.Domains.conjugation f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph := by
  obtain ⟨x,hx,hw⟩ := (indexedHamiltonian_graph_weak_iff g P i u f).mp h
  apply (indexedHamiltonian_graph_weak_iff g P i _ _).mpr
  refine ⟨energyConjugation P x,by rw [energyConjugation_intertwines,hx],?_⟩
  intro w
  have hc := indexedFiberForm_conjugation g P i (energyConjugation P w) x
  rw [energyConjugation_involutive P w,hw,energyConjugation_intertwines,
    fockConjugation_inner_flip] at hc
  exact hc

theorem indexedHamiltonian_graph_reflection (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u f : Fock.Space)
    (h : (u,f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph) :
    (Energy.Domains.reflection u,Energy.Domains.reflection f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g (-P) i)).graph := by
  obtain ⟨x,hx,hw⟩ := (indexedHamiltonian_graph_weak_iff g P i u f).mp h
  apply (indexedHamiltonian_graph_weak_iff g (-P) i _ _).mpr
  refine ⟨energyReflection P x,by rw [energyReflection_intertwines,hx],?_⟩
  intro w
  have hc := indexedFiberForm_reflection g P i ((energyReflection P).symm w) x
  rw [LinearIsometryEquiv.apply_symm_apply,hw,energyReflection_symm_intertwines,
    fockReflection_inner_flip] at hc
  exact hc

theorem indexedHamiltonian_graph_conjugation_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u f : Fock.Space) :
    (Energy.Domains.conjugation u,Energy.Domains.conjugation f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph ↔
      (u,f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph := by
  constructor
  · intro h
    simpa only [Energy.Domains.conjugation_involutive u,Energy.Domains.conjugation_involutive f] using
      indexedHamiltonian_graph_conjugation g P i _ _ h
  · exact indexedHamiltonian_graph_conjugation g P i u f

theorem indexedHamiltonian_graph_reflection_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u f : Fock.Space) :
    (Energy.Domains.reflection u,Energy.Domains.reflection f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g (-P) i)).graph ↔
      (u,f) ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).graph := by
  constructor
  · intro h
    have hh := indexedHamiltonian_graph_reflection g (-P) i
      (Energy.Domains.reflection u) (Energy.Domains.reflection f) h
    rw [neg_neg] at hh
    rw [Energy.Domains.reflection_involutive u] at hh
    rw [Energy.Domains.reflection_involutive f] at hh
    exact hh
  · exact indexedHamiltonian_graph_reflection g P i u f

theorem indexedHamiltonian_domain_conjugation_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u : Fock.Space) :
    Energy.Domains.conjugation u ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).domain ↔
      u ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).domain := by
  constructor <;> intro hu
  · have h := indexedHamiltonian_graph_conjugation g P i _ _
      ((MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_graph ⟨Energy.Domains.conjugation u,hu⟩)
    rw [Energy.Domains.conjugation_involutive u] at h
    exact (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_domain_of_mem_graph h
  · exact (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_domain_of_mem_graph
      (indexedHamiltonian_graph_conjugation g P i _ _
        ((MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_graph ⟨u,hu⟩))

theorem indexedHamiltonian_domain_reflection_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (u : Fock.Space) :
    Energy.Domains.reflection u ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g (-P) i)).domain ↔
      u ∈ (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).domain := by
  constructor <;> intro hu
  · have h := indexedHamiltonian_graph_reflection g (-P) i _ _
      ((MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g (-P) i)).mem_graph ⟨Energy.Domains.reflection u,hu⟩)
    rw [neg_neg] at h
    rw [Energy.Domains.reflection_involutive u] at h
    exact (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_domain_of_mem_graph h
  · exact (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g (-P) i)).mem_domain_of_mem_graph
      (indexedHamiltonian_graph_reflection g P i _ _
        ((MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)).mem_graph ⟨u,hu⟩))

theorem hamiltonian_graph_conjugation_iff (g : ℝ) (P : Fock.Momentum) (u f : Fock.Space) :
    (Energy.Domains.conjugation u,Energy.Domains.conjugation f) ∈ (hamiltonian g P).graph ↔
      (u,f) ∈ (hamiltonian g P).graph := by
  simpa only [Hamiltonian.form_associatedOperator] using
    Symmetry.indexedHamiltonian_graph_conjugation_iff g P none u f

theorem hamiltonian_graph_reflection_iff (g : ℝ) (P : Fock.Momentum) (u f : Fock.Space) :
    (Energy.Domains.reflection u,Energy.Domains.reflection f) ∈ (hamiltonian g (-P)).graph ↔
      (u,f) ∈ (hamiltonian g P).graph := by
  simpa only [Hamiltonian.form_associatedOperator] using
    Symmetry.indexedHamiltonian_graph_reflection_iff g P none u f

end WeakCoupling.Symmetry
