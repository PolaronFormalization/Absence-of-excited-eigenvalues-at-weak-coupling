module

public import WeakCoupling.Interaction.Sectors.TwoSector
public import WeakCoupling.Analysis.Forms.SourceResolvent
public import WeakCoupling.Symmetry.CoerciveTransport

/-!
# Inverse

The nonvacuum weak operator and its coercive inverse, before any ground energy is
constructed.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.GroundState

def nonvacuumBaseOperator (g : ℝ) (P : Fock.Momentum) : Hamiltonian.HighEnergySpace P 1 →L[ℂ] Hamiltonian.HighEnergySpace P 1 :=
  MathPhys.CoerciveForm.riesz (Hamiltonian.compressedForm g P 1 none) -
    ((Hamiltonian.compressedForm g P 1 none).shift : ℂ) •
      ((Hamiltonian.highEnergyEmbedding P 1).adjoint.comp (Hamiltonian.highEnergyEmbedding P 1))

def nonvacuumOperator (g : ℝ) (P : Fock.Momentum) (lam : ℝ) : Hamiltonian.HighEnergySpace P 1 →L[ℂ] Hamiltonian.HighEnergySpace P 1 :=
  Analysis.Forms.sourceOperator (nonvacuumBaseOperator g P) (Hamiltonian.highEnergyEmbedding P 1) lam

theorem nonvacuumBaseOperator_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) :
    (nonvacuumBaseOperator g P).adjoint = nonvacuumBaseOperator g P := by
  simp only [nonvacuumBaseOperator,map_sub,map_smulₛₗ,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,Complex.conj_ofReal,(MathPhys.CoerciveForm.riesz_spec _).2.1]

theorem nonvacuumOperator_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) (lam : ℝ) :
    (nonvacuumOperator g P lam).adjoint = nonvacuumOperator g P lam :=
  Analysis.Forms.sourceOperator_isSelfAdjoint _ _ (nonvacuumBaseOperator_isSelfAdjoint g P) lam

theorem nonvacuumOperator_spec (g : ℝ) (P : Fock.Momentum) (lam : ℝ) (w u : Hamiltonian.HighEnergySpace P 1) :
    ⟪w,nonvacuumOperator g P lam u⟫_ℂ = (Hamiltonian.compressedForm g P 1 none).form w u -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P 1 w,Hamiltonian.highEnergyEmbedding P 1 u⟫_ℂ := by
  simp only [nonvacuumOperator,Analysis.Forms.sourceOperator,nonvacuumBaseOperator,sub_apply,
    smul_apply,ContinuousLinearMap.comp_apply,inner_sub_right,inner_smul_right]
  rw [← (MathPhys.CoerciveForm.riesz_spec (Hamiltonian.compressedForm g P 1 none)).1]
  simp only [(Hamiltonian.highEnergyEmbedding P 1).adjoint_inner_right]
  rw [MathPhys.CoerciveForm.shifted_apply]
  have he : (Hamiltonian.compressedForm g P 1 none).embedding = Hamiltonian.highEnergyEmbedding P 1 := rfl
  rw [he]
  ring

def nonvacuumCoercivity (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (hg : |g| ≤ 1/4) (hlam : lam < Interaction.Sectors.nonvacuumThreshold g) : Symmetry.CompressedCoercivity g lam P 1 none where
  operator := nonvacuumOperator g P lam
  selfadjoint := nonvacuumOperator_isSelfAdjoint g P lam
  lower := min (1-|g|) ((Interaction.Sectors.nonvacuumThreshold g-lam)/2)
  positive := Interaction.Sectors.nonvacuum_coercivity_positive g lam hg hlam
  representative := nonvacuumOperator_spec g P lam
  bound u := by
    have h := Interaction.Sectors.fiberForm_nonvacuum_coercive g lam P u hg hlam
    have hi : (⟪Hamiltonian.highEnergyEmbedding P 1 u,Hamiltonian.highEnergyEmbedding P 1 u⟫_ℂ).re =
        ‖Hamiltonian.highEnergyEmbedding P 1 u‖^2 := by
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (Hamiltonian.highEnergyEmbedding P 1 u)).symm
    rw [nonvacuumOperator_spec,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hi]
    exact h

def sourceSolution (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (hg : |g| ≤ 1/4) (hlam : lam < Interaction.Sectors.nonvacuumThreshold g) : Hamiltonian.HighEnergySpace P 1 :=
  Symmetry.compressedCoerciveSolution (nonvacuumCoercivity g P lam hg hlam) (Symmetry.highFiberSourceLoad g P 1)

theorem sourceSolution_equation (g : ℝ) (P : Fock.Momentum) (lam : ℝ)
    (hg : |g| ≤ 1/4) (hlam : lam < Interaction.Sectors.nonvacuumThreshold g) (w : Hamiltonian.HighEnergySpace P 1) :
    (Hamiltonian.compressedForm g P 1 none).form w (sourceSolution g P lam hg hlam) -
      (lam : ℂ)*⟪Hamiltonian.highEnergyEmbedding P 1 w,Hamiltonian.highEnergyEmbedding P 1 (sourceSolution g P lam hg hlam)⟫_ℂ =
        Symmetry.highFiberSourceLoad g P 1 w :=
  Symmetry.compressedCoerciveSolution_equation (nonvacuumCoercivity g P lam hg hlam) _ w

end WeakCoupling.GroundState
