module

public import WeakCoupling.Cutoff.Inverse.CorrectionConvergence
public import WeakCoupling.Feshbach.Correction

/-!
# Identifying the limiting high-sector correction

Uniqueness of the weak inverse identifies the singular reference inverse with the threshold high-sector inverse. Their one-particle Schur corrections are therefore equal.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Construction

variable (e : ℝ) (P : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
  (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem singularTwoSectorReferenceInverse_weak (f w : Hamiltonian.HighEnergySpace P 2) :
    (Hamiltonian.compressedForm g P 2 none).form w (Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs f) -
      ((e+1 : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding P 2 w,
        Hamiltonian.highEnergyEmbedding P 2 (Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs f)⟫_ℂ = ⟪w,f⟫_ℂ := by
  have haux : ∀ f w : Hamiltonian.HighEnergySpace (-(-P)) 2,
      (Hamiltonian.compressedForm g (-(-P)) 2 none).form w
        (Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs f) -
      ((e-1+(2 : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-(-P)) 2 w,
        Hamiltonian.highEnergyEmbedding (-(-P)) 2
          (Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs f)⟫_ℂ = ⟪w,f⟫_ℂ := by
    intro f w
    have hspec := Resolvent.Auxiliary.compressedEnergyOperator_spec 2 e (-P) (by norm_num) he g w
      (Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs f)
    have hr := congrArg (fun A : Hamiltonian.HighEnergySpace (-(-P)) 2 →L[ℂ] Hamiltonian.HighEnergySpace (-(-P)) 2 => A f)
      (Resolvent.Auxiliary.compressedEnergyInverse_right 2 e (-P) (by norm_num) he g hg hs)
    exact hspec.symm.trans (congrArg (fun u : Hamiltonian.HighEnergySpace (-(-P)) 2 => ⟪w,u⟫_ℂ) hr)
  have hfw := haux f w
  change (Hamiltonian.compressedForm g (-(-P)) 2 none).form w
      (Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs f) -
    ((e-1+(2 : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-(-P)) 2 w,
      Hamiltonian.highEnergyEmbedding (-(-P)) 2
        (Resolvent.Auxiliary.compressedEnergyInverse 2 e (-P) (by norm_num) he g hg hs f)⟫_ℂ = ⟪w,f⟫_ℂ at hfw
  rw [show e-1+(2 : ℝ)=e+1 by ring,neg_neg] at hfw
  simpa only [Cutoff.Inverse.singularTwoSectorInverse] using hfw

variable (hquarter : |g| ≤ 1/4) (heLower : -Interaction.Sectors.sectorEnergyConstant * |g|^2 ≤ e)
  (hquadratic : Interaction.Sectors.sectorQuadraticConstant * |g|^2 ≤ 1/8)

theorem singularTwoSectorReferenceInverse_eq_threshold :
    Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs =
      Feshbach.highInverse g e 0 P hquarter heLower he.2 (by norm_num) hquadratic := by
  apply ContinuousLinearMap.ext
  intro f
  have hr : Feshbach.highOperator g P (e+1)
      (Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs f) = f := by
    apply ext_inner_left ℂ
    intro w
    rw [Feshbach.highOperator_spec]
    exact singularTwoSectorReferenceInverse_weak e P he g hg hs f w
  have hl := Feshbach.highInverse_left_apply g e 0 P hquarter heLower he.2 (by norm_num)
    hquadratic (Cutoff.Inverse.singularTwoSectorInverse e P he g hg hs f)
  simp only [sub_zero] at hl
  exact hl.symm.trans (congrArg
    (Feshbach.highInverse g e 0 P hquarter heLower he.2 (by norm_num) hquadratic) hr)

theorem singularEnergySchurCorrection_eq_threshold :
    Cutoff.Inverse.singularSchurCorrection e P he g hg hs =
      Feshbach.correction g e 0 P hquarter heLower he.2 (by norm_num) hquadratic := by
  unfold Cutoff.Inverse.singularSchurCorrection Feshbach.correction
  rw [singularTwoSectorReferenceInverse_eq_threshold e P he g hg hs hquarter heLower hquadratic]

end WeakCoupling.Kernel.Construction
