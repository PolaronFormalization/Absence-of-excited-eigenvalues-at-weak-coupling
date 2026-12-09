module

public import WeakCoupling.Kernel.Regularity.PhysicalConjugation
public import WeakCoupling.Symmetry.FieldConjugation

/-!
# Reality of the kernels

Conjugation symmetry of the source and resolvent implies that the scalar threshold kernels take real values.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace WeakCoupling.Kernel.Regularity

theorem fockConjugation_vacuum : Energy.Domains.conjugation Fock.vacuum = Fock.vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    apply (Energy.physicalSector 0).injective
    apply Lp.ext
    have hv : Energy.physicalSector 0 (Fock.vacuum 0) =ᵐ[Fock.sectorMeasure 0]
        (fun _ => (1 : ℂ)) := by
      rw [Fock.vacuum_zero]
      change Fock.vacuumEmbedding (1 : ℂ) =ᵐ[Fock.sectorMeasure 0] (fun _ => (1 : ℂ))
      exact Fock.vacuumEmbedding_ae (1 : ℂ)
    filter_upwards [Energy.Domains.conjugation_physical Fock.vacuum 0,hv] with k hk hv
    rw [hk,hv,map_one]
  | succ n =>
    change Energy.Domains.sectorConjugation (n+1) (Fock.vacuum (n+1)) = Fock.vacuum (n+1)
    rw [Fock.vacuum_succ,Symmetry.sectorConjugation_zero]

private theorem real_pairing (u v : Fock.Space)
    (hu : Energy.Domains.conjugation u = u) (hv : Energy.Domains.conjugation v = v) :
    (starRingEnd ℂ) ⟪u,v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [←Symmetry.fockConjugation_inner,hu,hv]

variable (e : ℝ) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ) (hg : |g| ≤ 1)
    (hs : Resolvent.Auxiliary.resolventConstant * |g| ≤ 1/2)

theorem j_conj (P q r : Fock.Momentum) :
    (starRingEnd ℂ) (Kernel.Construction.thresholdKernelJ e he g hg hs P q r) =
      Kernel.Construction.thresholdKernelJ e he g hg hs P q r := by
  have hh (t : Fock.Momentum) := auxiliaryGroundSourceVector_conjugation e t he g hg hs
  have hv (t : Fock.Momentum) : Energy.Domains.conjugation
      (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e t he g hg hs) =
      Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e t he g hg hs := by
    change Symmetry.fockConjugationIsometry (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e t he g hg hs) = _
    rw [map_sub]
    exact congrArg₂ (fun u v : Fock.Space => u-v) fockConjugation_vacuum (hh t)
  have hZ : Energy.Domains.conjugation (Resolvent.Auxiliary.z e (P+q+r) he g hg hs
      (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs)) =
      Resolvent.Auxiliary.z e (P+q+r) he g hg hs
      (Fock.vacuum-Resolvent.Auxiliary.groundSourceVector e r he g hg hs) := by
    change Energy.Domains.conjugation (Resolvent.Auxiliary.extendedResolvent 0 e (P+q+r) he g hg hs _) = _
    rw [auxiliaryExtendedResolvent_conjugation 0 e (P+q+r) (by norm_num) he g hg hs,hv r]
    rfl
  have hX : Energy.Domains.conjugation (Resolvent.Auxiliary.x e he g hg hs P
      (Resolvent.Auxiliary.groundSourceVector e r he g hg hs)) =
      Resolvent.Auxiliary.x e he g hg hs P (Resolvent.Auxiliary.groundSourceVector e r he g hg hs) := by
    change Energy.Domains.conjugation (Resolvent.Auxiliary.extendedResolvent 2 e (-P) he g hg hs _) = _
    rw [auxiliaryExtendedResolvent_conjugation 2 e (-P) (by norm_num) he g hg hs,hh r]
    rfl
  unfold Kernel.Construction.thresholdKernelJ
  rw [map_add,real_pairing _ _ (hv q) hZ,real_pairing _ _ (hh q) hX]

theorem c_conj (P q r : Fock.Momentum) :
    (starRingEnd ℂ) (Kernel.Construction.thresholdKernelC e he g hg hs P q r) =
      Kernel.Construction.thresholdKernelC e he g hg hs P q r := by
  unfold Kernel.Construction.thresholdKernelC
  rw [map_sub,Complex.conj_ofReal,j_conj]

theorem j_ofReal_re (P q r : Fock.Momentum) :
    ((Kernel.Construction.thresholdKernelJ e he g hg hs P q r).re : ℂ) = Kernel.Construction.thresholdKernelJ e he g hg hs P q r := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (j_conj e he g hg hs P q r)
    simp only [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

theorem c_ofReal_re (P q r : Fock.Momentum) :
    ((Kernel.Construction.thresholdKernelC e he g hg hs P q r).re : ℂ) = Kernel.Construction.thresholdKernelC e he g hg hs P q r := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (c_conj e he g hg hs P q r)
    simp only [Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

end WeakCoupling.Kernel.Regularity
