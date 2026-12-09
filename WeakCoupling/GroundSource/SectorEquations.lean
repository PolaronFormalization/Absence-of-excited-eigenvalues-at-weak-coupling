module

public import WeakCoupling.GroundSource.Projections
public import WeakCoupling.Feshbach.BlockForm
public import WeakCoupling.Fock.Commutators.ProjectedCore

/-!
# Full-domain equations for the singular source

The singular ground source satisfies weak equations in the one-particle and high-sector
form domains. The high-sector equation includes the physical mass operator induced by
the energy embedding.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundSource

def oneTest (P : Fock.Momentum) (f : Energy.OneParticleSpace P) : Hamiltonian.HighEnergySpace P 1 :=
  ⟨Feshbach.energyLift P f,by
    apply (Hamiltonian.highEnergy_mem_iff P 1 _).mpr
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines,Feshbach.energyLift_physical]
    apply lp.ext
    funext n
    rw [Fock.highSectorProjection_apply]
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn]
    · rw [ite_eq_right hn,Fock.oneParticleInclusion_apply,
        lp.single_apply_ne _ _ _ (show n ≠ 1 by omega)]⟩

def highTest (P : Fock.Momentum) (w : Hamiltonian.HighEnergySpace P 2) : Hamiltonian.HighEnergySpace P 1 :=
  ⟨(w : EnergySpace P),by
    apply (Hamiltonian.highEnergy_mem_iff P 1 _).mpr
    apply Energy.embedding_injective P
    rw [Energy.highProjection_intertwines]
    exact (Hamiltonian.highSector_mem_iff 1 _).mp
      (Fock.Commutators.highSector_mem_of_succ 1 _ (Hamiltonian.highEnergyEmbedding P 2 w).property)⟩

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem zero_join :
    Feshbach.energyJoin 0 0 (oneEnergy e he g hg hs)
      (highEnergy e he g hg hs) = (energy e he g hg hs : EnergySpace 0) := by
  simpa only [Feshbach.energyJoin,zero_smul,zero_add] using one_high_decomposition e he g hg hs

theorem one_equation (f : Energy.OneParticleSpace 0) :
    ⟪f,(1-(e : ℂ) • Feshbach.massOperator 0) (oneEnergy e he g hg hs) +
      (Feshbach.coupling g 0).adjoint (highEnergy e he g hg hs)⟫_ℂ =
      Energy.oneParticleSourceLoad g 0 f := by
  have h := energy_weak e he g hg hs (oneTest 0 f)
  change (Hamiltonian.form g 0 none).form (Feshbach.energyLift 0 f)
      (energy e he g hg hs : EnergySpace 0) -
    (e : ℂ)*⟪Energy.embedding 0 (Feshbach.energyLift 0 f),
      Energy.embedding 0 (energy e he g hg hs : EnergySpace 0)⟫_ℂ =
    Energy.sourceLoad g 0 (Feshbach.energyLift 0 f) at h
  rw [←zero_join,Feshbach.blockForm_one_row,Feshbach.sourceLoad_onePhonon] at h
  simpa only [map_zero,zero_add] using h

theorem high_equation_test (w : Hamiltonian.HighEnergySpace 0 2) :
    ⟪w,Feshbach.coupling g 0 (oneEnergy e he g hg hs) +
      Feshbach.highOperator g 0 e (highEnergy e he g hg hs)⟫_ℂ = 0 := by
  have h := energy_weak e he g hg hs (highTest 0 w)
  change (Hamiltonian.form g 0 none).form (w : EnergySpace 0)
      (energy e he g hg hs : EnergySpace 0) -
    (e : ℂ)*⟪Energy.embedding 0 (w : EnergySpace 0),
      Energy.embedding 0 (energy e he g hg hs : EnergySpace 0)⟫_ℂ =
    Energy.sourceLoad g 0 (w : EnergySpace 0) at h
  rw [←zero_join,Feshbach.blockForm_high_row,Feshbach.sourceLoad_high_two] at h
  exact h

theorem high_equation :
    Feshbach.coupling g 0 (oneEnergy e he g hg hs) +
      Feshbach.highOperator g 0 e (highEnergy e he g hg hs) = 0 := by
  apply ext_inner_left ℂ
  intro w
  rw [inner_zero_right]
  exact high_equation_test e he g hg hs w

theorem twoSectorOperator_ground_shift (g e : ℝ) (P : Fock.Momentum) :
    Feshbach.highOperator g P e = Feshbach.highOperator g P (e+1) +
      (Hamiltonian.highEnergyEmbedding P 2).adjoint.comp (Hamiltonian.highEnergyEmbedding P 2) := by
  unfold Feshbach.highOperator Analysis.Forms.sourceOperator
  simp only [Complex.ofReal_add,Complex.ofReal_one,add_smul,one_smul]
  abel

theorem high_shifted_equation :
    Feshbach.highOperator g 0 (e+1) (highEnergy e he g hg hs) +
      (Hamiltonian.highEnergyEmbedding 0 2).adjoint (Hamiltonian.highEnergyEmbedding 0 2 (highEnergy e he g hg hs)) =
      -(Feshbach.coupling g 0 (oneEnergy e he g hg hs)) := by
  have h := high_equation e he g hg hs
  rw [twoSectorOperator_ground_shift,add_apply,ContinuousLinearMap.comp_apply] at h
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans h)

end WeakCoupling.GroundSource
