module

public import WeakCoupling.Cutoff.Inverse.InverseBounds

/-!
# The cutoff source-solution error

The difference of source solutions is split into an inverse error and a source-load
error. Their norm estimates combine into a quantitative bound in the common energy
space.
-/

@[expose] public section

noncomputable section
namespace WeakCoupling.Cutoff.Inverse

variable (n : ℕ) (e : ℝ) (p0 p : Fock.Momentum) (hn : n ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hsmall : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem referenceSourceSolution_error (Λ : Analysis.PositiveCutoff) (hΛone : 1 ≤ Λ.val)
    (R S : ℝ) (hR : 0 ≤ R) (hdist : ‖p0-p‖ ≤ R)
    (hp : ‖p‖ ≤ S) (hΛ : max 1 (2*S) ≤ Λ.val) :
    ‖referenceSourceSolution n e p0 p hn he g hg hsmall Λ -
      singularReferenceSourceSolution n e p0 p hn he g hg hsmall‖ ≤
      (12*(1+R^2))*((Real.sqrt (56*Analysis.Measure.unitBallVolume)*|g|/Real.sqrt Λ.val)*
        Energy.momentumChangeConstant (-p) (-p0)) +
      (72*(1+R^2)*Interaction.LiebYamazaki.tailConstant*|g|/Real.sqrt Λ.val)*
        ‖singularReferenceSourceLoad g p0 p n‖ := by
  let Q := referenceInverse n e p0 p hn he g hg hsmall Λ
  let T := singularReferenceInverse n e p0 p hn he g hg hsmall
  let F := referenceSourceLoad g p0 p n Λ.val
  let H := singularReferenceSourceLoad g p0 p n
  let z := Analysis.Forms.loadRiesz F
  let w := Analysis.Forms.loadRiesz H
  have hid : Q z - T w = Q (z-w) + (Q-T) w := by
    rw [Q.map_sub]
    change Q z - T w = (Q z-Q w)+(Q w-T w)
    abel
  have hz : ‖z-w‖ = ‖F-H‖ := by
    have hmap := (Analysis.Forms.loadRieszLinearIsometry (V := Hamiltonian.HighEnergySpace (-p0) n)).map_sub F H
    change Analysis.Forms.loadRiesz (F-H) = z-w at hmap
    rw [← hmap]
    exact Analysis.Forms.loadRiesz_norm (F-H)
  change ‖Q z-T w‖ ≤ _
  rw [hid]
  calc
    _ ≤ ‖Q (z-w)‖ + ‖(Q-T) w‖ := norm_add_le _ _
    _ ≤ ‖Q‖*‖z-w‖ + ‖Q-T‖*‖w‖ := add_le_add (Q.le_opNorm _) ((Q-T).le_opNorm _)
    _ = ‖Q‖*‖F-H‖ + ‖Q-T‖*‖H‖ := by rw [hz,Analysis.Forms.loadRiesz_norm]
    _ ≤ _ := add_le_add
      (mul_le_mul (referenceInverse_norm_le n e p hn he g hg hsmall p0 Λ R hR hdist)
        (referenceSourceLoad_error g S Λ.val p0 p n hp hΛ) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right
        (referenceInverse_error n e p0 p hn he g hg hsmall Λ hΛone R hR hdist) (norm_nonneg H))

end WeakCoupling.Cutoff.Inverse
