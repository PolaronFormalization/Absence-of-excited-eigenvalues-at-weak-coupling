module

public import WeakCoupling.Cutoff.Domain
public import WeakCoupling.Cutoff.Inverse.PhysicalResolvent
public import WeakCoupling.PullThrough.Operator.EnergyField
public import WeakCoupling.Cutoff.Convergence.FormRepresentatives

/-!
# Cutoff resolvents in the free graph domain

The cutoff domain theorem places the cutoff resolvent vector in the free operator
domain. Graph estimates then produce an annihilation field valued in a fixed energy
space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.PullThrough.Operator

theorem cutoffShiftGraph_fixed_pairing (m : ℕ) (e : ℝ) (p0 p : Fock.Momentum)
    (hm : m ≤ 2) (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (g : ℝ)
    (Λ : Analysis.PositiveCutoff) (q r : Hamiltonian.HighSectorSpace m)
    (v : Hamiltonian.HighEnergySpace (-p0) m) (hv : Hamiltonian.highEnergyEmbedding (-p0) m v = q)
    (hgraph : (q,r) ∈ (LinearPMap.shift (Hamiltonian.compressed g (-p) m (some Λ))
      ((e-1+(m : ℝ) : ℝ) : ℂ)).graph) (w : Hamiltonian.HighEnergySpace (-p0) m) :
    ⟪w,Cutoff.Convergence.formOperator m e p0 p hm he g Λ v⟫_ℂ =
      ⟪Hamiltonian.highEnergyEmbedding (-p0) m w,r⟫_ℂ := by
  have hfull := (LinearPMap.shift_graph_iff
    (Hamiltonian.compressed g (-p) m (some Λ)) ((e-1+(m : ℝ) : ℝ) : ℂ) (q,r)).mp hgraph
  obtain ⟨x,hx,hweak⟩ := (Hamiltonian.compressed_graph_iff g (-p) m (some Λ) q
    (r+((e-1+(m : ℝ) : ℝ) : ℂ) • q)).mp hfull
  have hxeq : x = Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) m v := by
    apply Hamiltonian.highEnergyEmbedding_injective (-p) m
    rw [hx,Cutoff.Inverse.highEnergyCoordinateChange_physical,hv]
  have h := hweak (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) m w)
  rw [hxeq] at h
  change (Hamiltonian.compressedForm g (-p) m (some Λ)).form
    (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) m w) (Cutoff.Inverse.highEnergyCoordinateChange (-p) (-p0) m v) = _ at h
  have hsmul : ⟪Hamiltonian.highEnergyEmbedding (-p0) m w, ((e-1+(m : ℝ) : ℝ) : ℂ) • q⟫_ℂ =
      ((e-1+(m : ℝ) : ℝ) : ℂ) * ⟪Hamiltonian.highEnergyEmbedding (-p0) m w,q⟫_ℂ := by
    change ⟪(Hamiltonian.highEnergyEmbedding (-p0) m w : Fock.Space),
      ((e-1+(m : ℝ) : ℝ) : ℂ) • (q : Fock.Space)⟫_ℂ = _
    exact inner_smul_right _ _ _
  rw [Cutoff.Convergence.formOperator_spec,h,Cutoff.Inverse.highEnergyCoordinateChange_physical,
    inner_add_right,hsmul,← hv]
  ring

section FreeGraph
variable (n : ℕ) (e : ℝ) (p : Fock.Momentum) (hn : n ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)

def cutoffAuxiliaryFreeInput (f : Hamiltonian.HighSectorSpace n) : (Energy.freeOperator (-p)).domain :=
  ⟨(Cutoff.Inverse.resolvent n e p he Λ g hg hs f : Fock.Space),
    Cutoff.Domain.highDomain_subset_freeDomain g (-p) n Λ
      ((Cutoff.Inverse.resolvent_isResolvent n e p hn he Λ g hg hs).mem_domain f)⟩

def cutoffAuxiliaryGraphCoordinate (f : Hamiltonian.HighSectorSpace n) : Energy.GraphSpace (-p) :=
  (Energy.graphCoordinates (-p)).symm
    (Energy.graphWeightOperator (-p) (cutoffAuxiliaryFreeInput n e p hn he Λ g hg hs f))

theorem cutoffAuxiliaryGraphCoordinate_physical (f : Hamiltonian.HighSectorSpace n) :
    Energy.graphEmbedding (-p) (cutoffAuxiliaryGraphCoordinate n e p hn he Λ g hg hs f) =
      (Cutoff.Inverse.resolvent n e p he Λ g hg hs f : Fock.Space) :=
  Energy.graphEmbedding_product (-p) (cutoffAuxiliaryFreeInput n e p hn he Λ g hg hs f)

end FreeGraph

section LocalField
variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (hm : m+1 ≤ 2)
    (he : e ∈ Set.Icc (-1/4 : ℝ) 0) (Λ : Analysis.PositiveCutoff)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (R : ℝ) (hR : 0 ≤ R)
    (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

def cutoffAuxiliaryLocalEnergyField (f : Hamiltonian.HighSectorSpace (m+1)) :
    Lp (Hamiltonian.HighEnergySpace 0 m) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  restrictedHighEnergyFieldMap (-p) m K hK R hR hKR
    (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs f)

theorem cutoffAuxiliaryLocalEnergyField_physical (f : Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      (Hamiltonian.highEnergyEmbedding 0 m
        (cutoffAuxiliaryLocalEnergyField m e p hm he Λ g hg hs K hK R hR hKR f k) : Fock.Space) =
      Fock.annihilationField (Fock.Annihilation.numberCoordinates (-p)
        (cutoffAuxiliaryGraphCoordinate (m+1) e p hm he Λ g hg hs f)) k := by
  apply restrictedHighEnergyFieldMap_physical
  rw [cutoffAuxiliaryGraphCoordinate_physical]
  exact (Cutoff.Inverse.resolvent (m+1) e p he Λ g hg hs f).property

end LocalField

end WeakCoupling.PullThrough.Operator
