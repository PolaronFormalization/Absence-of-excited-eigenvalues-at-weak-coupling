module

public import WeakCoupling.Hamiltonian.Sectors
public import WeakCoupling.Hamiltonian.Basic

/-!
# Compression

Restriction of the energy form to sectors above a fixed phonon number defines closed
compressed forms and their associated operators.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Hamiltonian

theorem highEnergyEmbedding_injective (P : Fock.Momentum) (n : ℕ) :
    Function.Injective (highEnergyEmbedding P n) := by
  intro u v h
  apply Subtype.ext
  apply Energy.embedding_injective P
  exact congrArg (fun x : HighSectorSpace n => (x : Fock.Space)) h

theorem highEnergyEmbedding_dense (P : Fock.Momentum) (n : ℕ) : DenseRange (highEnergyEmbedding P n) := by
  have hd : DenseRange (fun x : EnergySpace P => highSectorProject n (Energy.embedding P x)) :=
    (highSectorProject_surjective n).denseRange.comp (Energy.embedding_dense P) (highSectorProject n).continuous
  have he (x : EnergySpace P) :
      highEnergyEmbedding P n (highEnergyProject P n x) = highSectorProject n (Energy.embedding P x) := by
    apply Subtype.ext
    exact Energy.highProjection_intertwines P n x
  have hs : Set.range (fun x : EnergySpace P => highSectorProject n (Energy.embedding P x)) ⊆
      Set.range (highEnergyEmbedding P n) := by
    rintro y ⟨x,rfl⟩
    exact ⟨highEnergyProject P n x,he x⟩
  exact Dense.mono hs hd

def compressedForm (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) :
    MathPhys.CoerciveForm (HighEnergySpace P n) (HighSectorSpace n) where
  embedding := highEnergyEmbedding P n
  embedding_injective := highEnergyEmbedding_injective P n
  embedding_dense := highEnergyEmbedding_dense P n
  form := ((form g P i).form.comp (HighEnergySpace P n).subtype).compl₂ (HighEnergySpace P n).subtype
  hermitian w u := (form g P i).hermitian w u
  continuous_form := by
    have h₁ : Continuous (fun q : HighEnergySpace P n × HighEnergySpace P n => (q.1 : EnergySpace P)) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun q : HighEnergySpace P n × HighEnergySpace P n => (q.2 : EnergySpace P)) :=
      continuous_subtype_val.comp continuous_snd
    change Continuous (fun q : HighEnergySpace P n × HighEnergySpace P n =>
      (⟪(q.1 : EnergySpace P),(q.2 : EnergySpace P)⟫_ℂ -
        ⟪Energy.embedding P (q.1 : EnergySpace P),Energy.embedding P (q.2 : EnergySpace P)⟫_ℂ) +
      ⟪(q.1 : EnergySpace P),Analysis.uniformIndexOperator (Interaction.fiberUniformData g P) i (q.2 : EnergySpace P)⟫_ℂ)
    exact ((h₁.inner h₂).sub (((Energy.embedding P).continuous.comp h₁).inner
      ((Energy.embedding P).continuous.comp h₂))).add
        (h₁.inner ((Analysis.uniformIndexOperator (Interaction.fiberUniformData g P) i).continuous.comp h₂))
  shift := (form g P i).shift
  lower := (form g P i).lower
  upper := (form g P i).upper
  lower_pos := (form g P i).lower_pos
  lower_le_upper := (form g P i).lower_le_upper
  lower_bound u := (form g P i).lower_bound u
  upper_bound u := (form g P i).upper_bound u

def compressed (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) : HighSectorSpace n →ₗ.[ℂ] HighSectorSpace n :=
  MathPhys.CoerciveForm.associatedOperator (compressedForm g P n i)

theorem compressed_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (i : Option Analysis.PositiveCutoff) :
    IsSelfAdjoint (compressed g P n i) :=
  MathPhys.CoerciveForm.associatedOperator_isSelfAdjoint (compressedForm g P n i)

end WeakCoupling.Hamiltonian
