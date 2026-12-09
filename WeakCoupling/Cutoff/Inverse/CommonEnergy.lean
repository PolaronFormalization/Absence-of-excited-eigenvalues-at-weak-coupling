module

public import WeakCoupling.Cutoff.Inverse.EnergyInverse

/-!
# Comparing inverses in one energy space

High-energy coordinate changes identify the physical domains at different total momenta.
Conjugating the cutoff and singular energy inverses into one fixed space makes their
operator-norm difference meaningful and preserves the tail estimate.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

def highEnergyCoordinateChange (P Q : Fock.Momentum) (n : ℕ) :
    Hamiltonian.HighEnergySpace Q n →L[ℂ] Hamiltonian.HighEnergySpace P n :=
  ((Energy.coordinateChange P Q).comp (Hamiltonian.HighEnergySpace Q n).subtypeL).codRestrict _ (by
    intro u
    apply (Hamiltonian.highEnergy_mem_iff P n _).mpr
    apply Energy.embedding_injective P
    change Energy.embedding P (Energy.highProjection P n (Energy.coordinateChange P Q u)) =
      Energy.embedding P (Energy.coordinateChange P Q u)
    rw [Energy.highProjection_intertwines,Energy.coordinateChange_intertwines,
      ← Energy.highProjection_intertwines,(Hamiltonian.highEnergy_mem_iff Q n u).mp u.property])

theorem highEnergyCoordinateChange_physical (P Q : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace Q n) :
    Hamiltonian.highEnergyEmbedding P n (highEnergyCoordinateChange P Q n u) = Hamiltonian.highEnergyEmbedding Q n u := by
  apply Subtype.ext
  exact Energy.coordinateChange_intertwines P Q u

theorem highEnergyCoordinateChange_cancel (P Q : Fock.Momentum) (n : ℕ) (u : Hamiltonian.HighEnergySpace P n) :
    highEnergyCoordinateChange P Q n (highEnergyCoordinateChange Q P n u) = u := by
  apply Subtype.ext
  apply Energy.embedding_injective P
  change Energy.embedding P (Energy.coordinateChange P Q (Energy.coordinateChange Q P u)) = Energy.embedding P u
  rw [Energy.coordinateChange_intertwines,Energy.coordinateChange_intertwines]

theorem highEnergyCoordinateChange_norm_le (P Q : Fock.Momentum) (n : ℕ) :
    ‖highEnergyCoordinateChange P Q n‖ ≤ Energy.momentumChangeConstant P Q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  change ‖Energy.coordinateChange P Q (u : EnergySpace Q)‖ ≤ _
  exact ((Energy.coordinateChange P Q).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (Energy.coordinateChange_norm_le P Q) (norm_nonneg u))

theorem highEnergyCoordinateChange_norm_sq (p0 p : Fock.Momentum) (n : ℕ) (R : ℝ)
    (hR : 0 ≤ R) (hdist : ‖p0-p‖ ≤ R) :
    ‖highEnergyCoordinateChange (-p0) (-p) n‖^2 ≤ 2*(1+R^2) := by
  have h := (sq_le_sq₀ (norm_nonneg (highEnergyCoordinateChange (-p0) (-p) n))
    (Real.sqrt_nonneg _)).mpr (highEnergyCoordinateChange_norm_le (-p0) (-p) n)
  rw [Real.sq_sqrt (by positivity)] at h
  have he : -p0 - -p = -(p0-p) := by module
  rw [he,norm_neg] at h
  have hd := (sq_le_sq₀ (norm_nonneg (p0-p)) hR).mpr hdist
  linarith

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

def referenceInverse (Λ : Analysis.PositiveCutoff) :
    Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n :=
  (highEnergyCoordinateChange (-p0) (-p) n).comp
    ((energyInverse n e p hn he g hg hsmall Λ).comp
      (highEnergyCoordinateChange (-p0) (-p) n).adjoint)

def singularReferenceInverse : Hamiltonian.HighEnergySpace (-p0) n →L[ℂ] Hamiltonian.HighEnergySpace (-p0) n :=
  (highEnergyCoordinateChange (-p0) (-p) n).comp
    ((Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall).comp
      (highEnergyCoordinateChange (-p0) (-p) n).adjoint)

theorem referenceInverse_error (Λ : Analysis.PositiveCutoff) (hΛ : 1 ≤ Λ.val)
    (R : ℝ) (hR : 0 ≤ R) (hdist : ‖p0-p‖ ≤ R) :
    ‖referenceInverse n e p0 p hn he g hg hsmall Λ -
      singularReferenceInverse n e p0 p hn he g hg hsmall‖ ≤
      72*(1+R^2)*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val := by
  let B := highEnergyCoordinateChange (-p0) (-p) n
  let D := energyInverse n e p hn he g hg hsmall Λ - Resolvent.Auxiliary.compressedEnergyInverse n e p hn he g hg hsmall
  have hd : referenceInverse n e p0 p hn he g hg hsmall Λ -
      singularReferenceInverse n e p0 p hn he g hg hsmall = B.comp (D.comp B.adjoint) := by
    apply ContinuousLinearMap.ext
    intro u
    change B _-B _ = B (_-_)
    exact (B.map_sub _ _).symm
  have hp : ‖B‖*‖B.adjoint‖ ≤ 2*(1+R^2) := by
    rw [ContinuousLinearMap.adjoint.norm_map B,← pow_two]
    exact highEnergyCoordinateChange_norm_sq p0 p n R hR hdist
  have hD := energyInverse_error n e p hn he g hg hsmall Λ hΛ
  rw [hd]
  calc
    _ ≤ ‖B‖*‖D.comp B.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖B‖*(‖D‖*‖B.adjoint‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg B)
    _ = (‖B‖*‖B.adjoint‖)*‖D‖ := by ring
    _ ≤ (2*(1+R^2))*‖D‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg D)
    _ ≤ (2*(1+R^2))*(36*Interaction.LiebYamazaki.tailConstant * |g| / Real.sqrt Λ.val) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by ring

end WeakCoupling.Cutoff.Inverse
