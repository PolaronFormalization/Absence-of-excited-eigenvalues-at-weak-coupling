module

public import WeakCoupling.GroundState.EnergyResolvent
public import WeakCoupling.GroundState.Nonnegative

/-!
# Spectral

A zero of the vacuum Schur function is the unique spectral value below the nonvacuum
coercivity threshold and equals the ground energy.
-/

@[expose] public section

open Froehlich.Signed.Fiber (hamiltonian)

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

theorem root_spectrum_below (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (e : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg e = 0) :
    LinearPMap.realSpectrum (hamiltonian g P) ∩ Set.Iio (Interaction.Sectors.nonvacuumThreshold g) = {(e : ℝ)} := by
  ext lam
  constructor
  · rintro ⟨hs,hl⟩
    by_cases hF : schurFunction g P hg ⟨lam,hl⟩ = 0
    · have he := schurFunction_root_unique g P hg ⟨lam,hl⟩ e hF hroot
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val he)
    · exact False.elim (hs (schurFunction_ne_zero_mem_resolvent g P hg ⟨lam,hl⟩ hF))
  · intro h
    have he : lam = (e : ℝ) := Set.mem_singleton_iff.mp h
    subst lam
    exact ⟨(schurVector_eigenvector g P hg e hroot).mem_realSpectrum,e.property⟩

theorem root_groundEnergy (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (e : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg e = 0) :
    LinearPMap.groundEnergy (hamiltonian g P) = (e : ℝ) := by
  apply LinearPMap.groundEnergy_eq_of_bottom (schurVector_eigenvector g P hg e hroot).mem_realSpectrum
  intro lam hl
  have hlam : lam < Interaction.Sectors.nonvacuumThreshold g := hl.trans e.property
  apply schurFunction_ne_zero_mem_resolvent g P hg ⟨lam,hlam⟩
  intro hF
  have he := schurFunction_root_unique g P hg ⟨lam,hlam⟩ e hF hroot
  have he' := congrArg Subtype.val he
  exact (ne_of_lt hl) he'

theorem root_energy_lower (g : ℝ) (P : Fock.Momentum) (hg : |g| ≤ 1/4)
    (e : Set.Iio (Interaction.Sectors.nonvacuumThreshold g)) (hroot : schurFunction g P hg e = 0) :
    -(Interaction.Sectors.sectorEnergyConstant*|g|^2) ≤ (e : ℝ) := by
  let u := schurVectorEnergy g P hg e
  have hn : 0 < ‖Energy.embedding P u‖^2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (schurVector_embedding_ne_zero g P hg e))
  have hb := Interaction.Sectors.fiberForm_global_lower g P u hg
  have he := schurVector_weak_equation g P hg e hroot u
  have hi : (⟪Energy.embedding P u,Energy.embedding P u⟫_ℂ).re = ‖Energy.embedding P u‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using
      (norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P u)).symm
  have hr := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hr
  rw [hi] at hr
  change ((Hamiltonian.form g P none).form u u).re = (e : ℝ)*‖Energy.embedding P u‖^2 at hr
  nlinarith

end WeakCoupling.GroundState
