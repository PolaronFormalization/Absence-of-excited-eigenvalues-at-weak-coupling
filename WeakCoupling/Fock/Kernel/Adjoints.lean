module

public import MathPhys
public import WeakCoupling.Fock.Kernel.Operators

/-!
# Adjoints of creation and annihilation

The maximal raising and lowering operators associated with adjoint sector maps are adjoints of one another. The result gives the pairing identity for creation and annihilation on their complete domains.
-/

@[expose] public section
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace WeakCoupling.Fock

section ShiftedGraphs
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

lemma sectorOutputMap_closed (W : lp E 2 →ₗ[ℂ] (∀ n, E n))
    (hW : ∀ n, Continuous (fun u : lp E 2 => W u n)) :
    IsClosed ((sectorOutputMap W).graph : Set (lp E 2 × lp E 2)) := by
  rw [sectorOutputMap_graph]
  have he : (sectorOutputGraph W : Set (lp E 2 × lp E 2)) =
      ⋂ n, {p : lp E 2 × lp E 2 | p.2 n = W p.1 n} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  exact isClosed_iInter (fun n =>
    isClosed_eq ((lp.evalCLM ℂ E 2 n).continuous.comp continuous_snd) ((hW n).comp continuous_fst))

lemma maximalSectorCreation_closed (C : ∀ n, E n →L[ℂ] E (n+1)) :
    IsClosed ((_root_.lp.raise C).graph : Set (lp E 2 × lp E 2)) := by
  have hgraph : ((_root_.lp.raise C).graph : Set (lp E 2 × lp E 2)) =
      ⋂ n, {p : lp E 2 × lp E 2 | p.2 n = lp.raiseAction C p.1 n} := by
    ext p
    rcases p with ⟨u, v⟩
    simpa only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, lp.raise] using
      lp.coordinateOperator_graph_iff (lp.raiseAction C) u v
  rw [hgraph]
  refine isClosed_iInter fun n => isClosed_eq
    ((lp.evalCLM ℂ E 2 n).continuous.comp continuous_snd) ?_
  cases n with
  | zero => exact continuous_const
  | succ n => exact ((C n).continuous.comp (lp.evalCLM ℂ E 2 n).continuous).comp continuous_fst

lemma finiteSector_le_creation (C : ∀ n, E n →L[ℂ] E (n+1)) :
    Analysis.HilbertSum.finiteSectorDomain E ≤ (_root_.lp.raise C).domain := by
  intro u hu
  obtain ⟨m,hm⟩ := (Analysis.HilbertSum.finiteSectorDomain_iff E u).mp hu
  apply (_root_.lp.raise_domain_iff C u).mpr
  apply summable_of_ne_finset_zero (s := Finset.range (m+1))
  intro n hn
  have hlt : m < n := by
    have h := show ¬ n < m+1 from fun h => hn (Finset.mem_range.mpr h)
    omega
  rw [hm n hlt,map_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]

lemma finiteSector_le_annihilation (A : ∀ n, E (n+1) →L[ℂ] E n) :
    Analysis.HilbertSum.finiteSectorDomain E ≤ (_root_.lp.lower A).domain := by
  intro u hu
  obtain ⟨m,hm⟩ := (Analysis.HilbertSum.finiteSectorDomain_iff E u).mp hu
  apply (_root_.lp.lower_domain_iff A u).mpr
  apply summable_of_ne_finset_zero (s := Finset.range (m+1))
  intro n hn
  have hlt : m < n+1 := by
    have h := show ¬ n < m+1 from fun h => hn (Finset.mem_range.mpr h)
    omega
  rw [hm (n+1) hlt,map_zero,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]

lemma maximalSectorAnnihilation_cutoff_succ (A : ∀ n, E (n+1) →L[ℂ] E n) (m : ℕ)
    (u : (_root_.lp.lower A).domain) :
    _root_.lp.lower A
      ⟨lp.truncation E (m+1) u,finiteSector_le_annihilation A (Analysis.HilbertSum.sectorCutoff_mem_finiteSectorDomain E (m+1) u)⟩ =
        lp.truncation E m (_root_.lp.lower A u) := by
  apply lp.ext
  funext n
  rw [lp.truncation_apply,_root_.lp.lower_apply,_root_.lp.lower_apply,lp.truncation_apply]
  by_cases h : n ≤ m <;> simp [h]

variable (C : ∀ n, E n →L[ℂ] E (n+1)) (A : ∀ n, E (n+1) →L[ℂ] E n)
  (hCA : ∀ n (x : E n) (y : E (n+1)), ⟪C n x,y⟫_ℂ = ⟪x,A n y⟫_ℂ)

include hCA in
lemma creation_annihilation_pairing (u : (_root_.lp.raise C).domain)
    (v : (_root_.lp.lower A).domain) :
    ⟪_root_.lp.raise C u,(v : lp E 2)⟫_ℂ =
      ⟪(u : lp E 2),_root_.lp.lower A v⟫_ℂ := by
  let w := _root_.lp.raise C u
  let z := _root_.lp.lower A v
  let g : ℕ → ℂ := fun n => ⟪w n,(v : lp E 2) n⟫_ℂ
  have hg : Summable g := lp.summable_inner w (v : lp E 2)
  have h₀ : g 0 = 0 := by
    change ⟪_root_.lp.raise C u 0,(v : lp E 2) 0⟫_ℂ = _
    rw [_root_.lp.raise_zero,inner_zero_left]
  calc
    _ = ∑' n, g n := lp.inner_eq_tsum _ _
    _ = ∑' n, g (n+1) := by rw [hg.tsum_eq_zero_add,h₀,zero_add]
    _ = ∑' n, ⟪(u : lp E 2) n,z n⟫_ℂ := by
      apply tsum_congr
      intro n
      change ⟪_root_.lp.raise C u (n+1),(v : lp E 2) (n+1)⟫_ℂ =
        ⟪(u : lp E 2) n,_root_.lp.lower A v n⟫_ℂ
      rw [_root_.lp.raise_succ,_root_.lp.lower_apply]
      exact hCA n _ _
    _ = _ := (lp.inner_eq_tsum _ _).symm

variable [∀ n, CompleteSpace (E n)]

end ShiftedGraphs

lemma smearedCreation_closed (f : _root_.Fock.OneParticleSpace) : (smearedCreation f).IsClosed :=
  maximalSectorCreation_closed (sectorCreation ordinarySectorKernel (scalarSmearingKernel f))

end WeakCoupling.Fock
