module

public import WeakCoupling.Fock.Commutators.MovingCutoff
public import WeakCoupling.Hamiltonian.CompressionCore
public import WeakCoupling.Hamiltonian.Vacuum

/-!
# High-sector projections of cutoff fields

Annihilation intertwines high-sector projections with the corresponding shifted particle
cutoff. The projected cutoff action is represented in the compressed operator graph,
including its domain and shift bookkeeping.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

def coreHighProjection (n : ℕ) (u : Fock.Core.domain) : Fock.Core.domain :=
  ⟨Fock.highSectorProjection n u,Fock.Core.highSectorProjection_mem n u⟩

theorem coreHighProjection_numberLift (n : ℕ) (u : Fock.Core.domain) :
    Fock.Core.numberLift (coreHighProjection n u) = Fock.numberFormHighProjection n (Fock.Core.numberLift u) := by
  apply Fock.numberFormEmbedding_injective
  rw [Fock.Core.numberLift_embedding,Fock.numberFormEmbedding_highProjection,Fock.Core.numberLift_embedding]
  rfl

theorem annihilationField_core_highProjection (m : ℕ) (u : Fock.Core.domain) :
    Fock.annihilationField (Fock.Core.numberLift (coreHighProjection (m+1) u)) =
      (Fock.highSectorProjection m).compLp (Fock.annihilationField (Fock.Core.numberLift u)) := by
  rw [coreHighProjection_numberLift]
  exact Fock.annihilationField_highProjection m (Fock.Core.numberLift u)

theorem annihilationField_core_highProjection_ae (m : ℕ) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift (coreHighProjection (m+1) u)) k =
        Fock.highSectorProjection m (Fock.annihilationField (Fock.Core.numberLift u) k) := by
  rw [coreHighProjection_numberLift]
  exact Fock.annihilationField_highProjection_ae m (Fock.Core.numberLift u)

theorem coreHighProjection_eq (n : ℕ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n) : coreHighProjection n u = u := by
  apply Subtype.ext
  exact (Hamiltonian.highSector_mem_iff n u).mp hu

theorem annihilationField_high_core_ae (m : ℕ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift u) k ∈ Hamiltonian.HighSectorSpace m := by
  have h := annihilationField_core_highProjection_ae m u
  rw [coreHighProjection_eq (m+1) u hu] at h
  filter_upwards [h] with k hk
  exact (Hamiltonian.highSector_mem_iff m _).mpr hk.symm

def coreProjectedCutoffShiftAction (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain) : Fock.Core.domain :=
  coreHighProjection n (coreCutoffActionCore g P Λ u) - ((e-1+(n : ℝ) : ℝ) : ℂ) • u

def compressedCutoffShiftCoreOutput (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n) : Hamiltonian.HighSectorSpace n :=
  Hamiltonian.highSectorProject n (coreCutoffAction g P Λ u) - ((e-1+(n : ℝ) : ℝ) : ℂ) • ⟨(u : Fock.Space),hu⟩

theorem compressedCutoffShiftCoreOutput_coe (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n) :
    (compressedCutoffShiftCoreOutput g P n Λ e u hu : Fock.Space) =
      (coreProjectedCutoffShiftAction g P n Λ e u : Fock.Space) := rfl

theorem compressedCutoffShift_core_graph (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n) :
    ((⟨(u : Fock.Space),hu⟩ : Hamiltonian.HighSectorSpace n),compressedCutoffShiftCoreOutput g P n Λ e u hu) ∈
      (LinearPMap.shift (Hamiltonian.compressed g P n (some Λ)) ((e-1+(n : ℝ) : ℝ) : ℂ)).graph := by
  apply (LinearPMap.shift_graph_iff _ _ _).mpr
  change ((⟨(u : Fock.Space),hu⟩ : Hamiltonian.HighSectorSpace n),
    (Hamiltonian.highSectorProject n (coreCutoffAction g P Λ u) - ((e-1+(n : ℝ) : ℝ) : ℂ) • ⟨(u : Fock.Space),hu⟩) +
      ((e-1+(n : ℝ) : ℝ) : ℂ) • ⟨(u : Fock.Space),hu⟩) ∈ (Hamiltonian.compressed g P n (some Λ)).graph
  rw [sub_add_cancel]
  exact Hamiltonian.compressedCutoff_core_graph g P n Λ u hu

theorem coreProjectedCutoffShiftAction_high (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n) :
    (coreProjectedCutoffShiftAction g P n Λ e u : Fock.Space) ∈ Hamiltonian.HighSectorSpace n := by
  rw [← compressedCutoffShiftCoreOutput_coe g P n Λ e u hu]
  exact (compressedCutoffShiftCoreOutput g P n Λ e u hu).property

theorem compressed_zero_shift_graph_iff (g : ℝ) (P : Fock.Momentum)
    (i : Option Analysis.PositiveCutoff) (c : ℂ) (u f : Hamiltonian.HighSectorSpace 0) :
    (u,f) ∈ (LinearPMap.shift (Hamiltonian.compressed g P 0 i) c).graph ↔
      ((u : Fock.Space),(f : Fock.Space)) ∈
        (LinearPMap.shift (MathPhys.CoerciveForm.associatedOperator (Hamiltonian.form g P i)) c).graph := by
  rw [LinearPMap.shift_graph_iff,LinearPMap.shift_graph_iff]
  exact Hamiltonian.compressed_zero_graph_iff g P i u (f+c • u)

end WeakCoupling.Fock.Commutators
