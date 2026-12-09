module

public import WeakCoupling.Symmetry.Annihilation
public import WeakCoupling.Fock.FieldPairing

/-!
# Creation

Creation covariance follows from the adjoint pairing and dense physical number-graph
embedding.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Symmetry

theorem ambientConjugation_inner (n : ℕ) (u v : Fock.AmbientSector n) :
    ⟪Energy.Domains.ambientConjugation n u,Energy.Domains.ambientConjugation n v⟫_ℂ = (starRingEnd ℂ) ⟪u,v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [Energy.Domains.ambientConjugation_ae n u, Energy.Domains.ambientConjugation_ae n v] with k hu hv
  rw [hu,hv]
  simp only [RCLike.inner_apply', map_mul, starRingEnd_self_apply]

theorem sectorConjugation_inner (n : ℕ) (u v : Fock.Sector n) :
    ⟪Energy.Domains.sectorConjugation n u,Energy.Domains.sectorConjugation n v⟫_ℂ = (starRingEnd ℂ) ⟪u,v⟫_ℂ := by
  rw [← (Energy.physicalSector n).inner_map_map, Energy.Domains.sectorConjugation_physical,
    Energy.Domains.sectorConjugation_physical, ambientConjugation_inner, LinearIsometry.inner_map_map]

theorem fockConjugation_inner (u v : Fock.Space) :
    ⟪Energy.Domains.conjugation u,Energy.Domains.conjugation v⟫_ℂ = (starRingEnd ℂ) ⟪u,v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc
    _ = ∑' n : ℕ, (starRingEnd ℂ) ⟪u n,v n⟫_ℂ :=
      tsum_congr (fun n => sectorConjugation_inner n (u n) (v n))
    _ = _ := by
      have he : (starRingEnd ℂ) (∑' n : ℕ, ⟪u n,v n⟫_ℂ) =
          ∑' n : ℕ, (starRingEnd ℂ) ⟪u n,v n⟫_ℂ := Complex.conjCLE.map_tsum
      exact he.symm

theorem creationRestriction_conjugation (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.creationRestriction (_root_.Fock.oneParticleConjugation f) (numberConjugation x) =
      Energy.Domains.conjugation (Fock.Field.creationRestriction f x) := by
  have ht (w : Fock.NumberFormSpace) :
      ⟪Fock.Field.creationRestriction (_root_.Fock.oneParticleConjugation f) (numberConjugation x),
        Fock.numberFormEmbedding (numberConjugation w)⟫_ℂ =
      ⟪Energy.Domains.conjugation (Fock.Field.creationRestriction f x),Fock.numberFormEmbedding (numberConjugation w)⟫_ℂ := by
    rw [Fock.smeared_adjoint_pairing, numberConjugation_intertwines, numberConjugation_intertwines,
      annihilationRestriction_conjugation, fockConjugation_inner,
      fockConjugation_inner, Fock.smeared_adjoint_pairing]
  apply ext_inner_right ℂ
  intro z
  exact Fock.numberFormEmbedding_dense.induction_on z
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    (fun w => by simpa only [numberConjugation_involutive w] using ht (numberConjugation w))

theorem creationRestriction_reflection (f : Fock.OneParticleSpace) (x : Fock.NumberFormSpace) :
    Fock.Field.creationRestriction (reflectOnePhonon f) (numberReflection x) =
      Energy.Domains.reflection (Fock.Field.creationRestriction f x) := by
  have ht (w : Fock.NumberFormSpace) :
      ⟪Fock.Field.creationRestriction (reflectOnePhonon f) (numberReflection x),
        Fock.numberFormEmbedding (numberReflection w)⟫_ℂ =
      ⟪Energy.Domains.reflection (Fock.Field.creationRestriction f x),Fock.numberFormEmbedding (numberReflection w)⟫_ℂ := by
    rw [Fock.smeared_adjoint_pairing, numberReflection_intertwines, numberReflection_intertwines,
      annihilationRestriction_reflection]
    change ⟪Energy.Domains.reflectionEquiv (Fock.numberFormEmbedding x),
        Energy.Domains.reflectionEquiv (Fock.Field.annihilationRestriction f w)⟫_ℂ =
      ⟪Energy.Domains.reflectionEquiv (Fock.Field.creationRestriction f x),Energy.Domains.reflectionEquiv (Fock.numberFormEmbedding w)⟫_ℂ
    rw [LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, Fock.smeared_adjoint_pairing]
  apply ext_inner_right ℂ
  intro z
  exact Fock.numberFormEmbedding_dense.induction_on z
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id))
    (fun w => by simpa only [numberReflection_involutive w] using ht (numberReflection w))

end WeakCoupling.Symmetry
