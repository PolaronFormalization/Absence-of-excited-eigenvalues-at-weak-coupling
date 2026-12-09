module

public import WeakCoupling.PullThrough.Operator.EnergyField

/-!
# Physical source fields and their dual lifts

The physical source in the pull-through identity is a local L² field. Applying the
adjoint of the energy embedding gives its corresponding energy-dual field.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (K : Set Fock.Momentum)

def restrictedHighAnnihilationField (x : Fock.NumberFormSpace) :
    Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  (Hamiltonian.highSectorProject m).compLp
    (LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K (Fock.annihilationField x))

theorem restrictedHighAnnihilationField_physical (x : Fock.NumberFormSpace)
    (hx : Fock.numberFormEmbedding x ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (restrictedHighAnnihilationField m K x k : Fock.Space) = Fock.annihilationField x k := by
  have hh := ae_restrict_of_ae (s := K) (annihilationField_mem_high_of_number_high m x hx)
  filter_upwards [(Hamiltonian.highSectorProject m).coeFn_compLp
    (LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K (Fock.annihilationField x)),
    LpToLpRestrictCLM_coeFn ℂ K (Fock.annihilationField x),hh] with k hm hr hh
  change ((Hamiltonian.highSectorProject m).compLp
    (LpToLpRestrictCLM Fock.Momentum Fock.Space ℂ volume 2 K (Fock.annihilationField x)) k : Fock.Space) = _
  rw [hm,hr]
  exact (Hamiltonian.highSector_mem_iff m _).mp hh

def localSource (x : Fock.NumberFormSpace) (u : Hamiltonian.HighSectorSpace m)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 ((volume : Measure Fock.Momentum).restrict K)) :
    Lp (Hamiltonian.HighSectorSpace m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  restrictedHighAnnihilationField m K x -
    ((ContinuousLinearMap.id ℂ ℂ).smulRight u).compLp (hv.toLp v)

theorem localSource_physical (x : Fock.NumberFormSpace)
    (hx : Fock.numberFormEmbedding x ∈ Hamiltonian.HighSectorSpace (m+1)) (u : Hamiltonian.HighSectorSpace m)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 ((volume : Measure Fock.Momentum).restrict K)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (localSource m K x u v hv k : Fock.Space) =
        Fock.annihilationField x k - v k • (u : Fock.Space) := by
  filter_upwards [Lp.coeFn_sub (restrictedHighAnnihilationField m K x)
      (((ContinuousLinearMap.id ℂ ℂ).smulRight u).compLp (hv.toLp v)),
    restrictedHighAnnihilationField_physical m K x hx,
    ((ContinuousLinearMap.id ℂ ℂ).smulRight u).coeFn_compLp (hv.toLp v),
    hv.coeFn_toLp] with k hs ha hm hvk
  simp only [Pi.sub_apply] at hs
  change ((restrictedHighAnnihilationField m K x -
    ((ContinuousLinearMap.id ℂ ℂ).smulRight u).compLp (hv.toLp v)) k : Fock.Space) = _
  rw [hs,hm,hvk]
  change (restrictedHighAnnihilationField m K x k : Fock.Space) -
    v k • (u : Fock.Space) = _
  rw [ha]

def localDualSource (x : Fock.NumberFormSpace) (u : Hamiltonian.HighSectorSpace m)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 ((volume : Measure Fock.Momentum).restrict K)) :
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  (Hamiltonian.highEnergyEmbedding 0 m).adjoint.compLp (localSource m K x u v hv)

theorem localDualSource_pairing (x : Fock.NumberFormSpace)
    (hx : Fock.numberFormEmbedding x ∈ Hamiltonian.HighSectorSpace (m+1)) (u : Hamiltonian.HighSectorSpace m)
    (v : Fock.Momentum → ℂ) (hv : MemLp v 2 ((volume : Measure Fock.Momentum).restrict K)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K), ∀ w : Hamiltonian.HighEnergySpace 0 m,
      ⟪w,localDualSource m K x u v hv k⟫_ℂ =
        ⟪(Hamiltonian.highEnergyEmbedding 0 m w : Fock.Space),
          Fock.annihilationField x k - v k • (u : Fock.Space)⟫_ℂ := by
  filter_upwards [(Hamiltonian.highEnergyEmbedding 0 m).adjoint.coeFn_compLp
      (localSource m K x u v hv),
    localSource_physical m K x hx u v hv] with k hj hp
  intro w
  change ⟪w,(Hamiltonian.highEnergyEmbedding 0 m).adjoint.compLp
    (localSource m K x u v hv) k⟫_ℂ = _
  rw [hj,(Hamiltonian.highEnergyEmbedding 0 m).adjoint_inner_right]
  change ⟪(Hamiltonian.highEnergyEmbedding 0 m w : Fock.Space),
    (localSource m K x u v hv k : Fock.Space)⟫_ℂ = _
  rw [hp]

end WeakCoupling.PullThrough.Operator
