module

public import WeakCoupling.Fock.FieldPairing
public import WeakCoupling.Hamiltonian.Sectors

/-!
# Creation from one particle into the high sectors

Creation on a one-particle vector defines a bounded map into the sectors with at least
two particles, supported entirely in sector two. The map agrees with smeared creation,
and its Hilbert adjoint satisfies the matching norm and pairing bounds.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Coupling

theorem sectorTwo_single_high (z : Fock.Sector 2) :
    lp.single (E := Fock.Sector) 2 2 z ∈ Hamiltonian.HighSectorSpace 2 := by
  apply (Hamiltonian.highSector_mem_iff 2 _).mpr
  apply lp.ext
  funext n
  rw [Fock.highSectorProjection_apply]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,lp.single_apply_ne _ _ _ (show n ≠ 2 by omega)]

def oneToHigh (v : Fock.OneParticleSpace) : Fock.OneParticleSpace →L[ℂ] Hamiltonian.HighSectorSpace 2 :=
  (((lp.singleContinuousLinearMap ℂ Fock.Sector 2 2).comp
    (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1)).comp
      Fock.oneParticleCoordinate.toLinearIsometry.toContinuousLinearMap).codRestrict _ (fun f => by
        change lp.single (E := Fock.Sector) 2 2
          (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1 (Fock.oneParticleCoordinate f)) ∈ Hamiltonian.HighSectorSpace 2
        exact sectorTwo_single_high _)

theorem oneToHigh_physical (v f : Fock.OneParticleSpace) :
    (oneToHigh v f : Fock.Space) = lp.single (E := Fock.Sector) 2 2
      (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1 (Fock.oneParticleCoordinate f)) := rfl

theorem oneToHigh_bound (v f : Fock.OneParticleSpace) :
    ‖oneToHigh v f‖ ≤ (Real.sqrt 2 * ‖v‖) * ‖f‖ := by
  change ‖lp.single (E := Fock.Sector) 2 2
    (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1 (Fock.oneParticleCoordinate f))‖ ≤ _
  rw [lp.norm_single (E := Fock.Sector) (by norm_num : (0 : ℝ≥0∞) < 2)]
  have h := ((Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1).le_opNorm
    (Fock.oneParticleCoordinate f)).trans (mul_le_mul_of_nonneg_right
      (Fock.sectorCreation_norm Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1)
      (norm_nonneg (Fock.oneParticleCoordinate f)))
  rw [Fock.oneParticleCoordinate.norm_map,Fock.Field.ordinaryKernel_norm] at h
  simpa using h

theorem oneToHigh_norm (v : Fock.OneParticleSpace) : ‖oneToHigh v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact oneToHigh_bound v

theorem oneToHigh_eq_creation (v f : Fock.OneParticleSpace) :
    (oneToHigh v f : Fock.Space) = Fock.Field.creationRestriction v (Fock.numberOneParticleLift f) := by
  apply lp.ext
  funext n
  rw [oneToHigh_physical]
  cases n with
  | zero =>
    rw [Fock.Field.creationRestriction_apply,Fock.smearedCreation_zero,
      lp.single_apply_ne _ _ _ (by decide : (0 : ℕ) ≠ 2)]
  | succ n =>
    rw [Fock.Field.creationRestriction_apply,Fock.smearedCreation_succ]
    change (lp.single (E := Fock.Sector) 2 2
      (Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) 1 (Fock.oneParticleCoordinate f))) (n+1) =
        Fock.sectorCreation Fock.ordinarySectorKernel (Fock.scalarSmearingKernel v) n
          (Fock.numberFormEmbedding (Fock.numberOneParticleLift f) n)
    rw [Fock.numberFormEmbedding_oneParticleLift,Fock.oneParticleInclusion_apply]
    by_cases hn : n = 1
    · subst n
      rw [lp.single_apply_self,lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ (show n+1 ≠ 2 by omega),lp.single_apply_ne _ _ _ hn,map_zero]

def highToOne (v : Fock.OneParticleSpace) : Hamiltonian.HighSectorSpace 2 →L[ℂ] Fock.OneParticleSpace :=
  (oneToHigh v).adjoint

theorem highToOne_pairing (v f : Fock.OneParticleSpace) (z : Hamiltonian.HighSectorSpace 2) :
    ⟪oneToHigh v f,z⟫_ℂ = ⟪f,highToOne v z⟫_ℂ :=
  ((oneToHigh v).adjoint_inner_right f z).symm

theorem highToOne_norm (v : Fock.OneParticleSpace) : ‖highToOne v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  calc
    ‖highToOne v‖ = ‖oneToHigh v‖ := ContinuousLinearMap.adjoint.norm_map _
    _ ≤ _ := oneToHigh_norm v

end WeakCoupling.Fock.Coupling
