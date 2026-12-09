module

public import WeakCoupling.Fock.Commutators.ProjectionField

/-!
# Projected pull-through graphs on the core

The moving-cutoff pull-through field is projected to the remaining high particle
sectors. Its graph identity gives the one-sector and two-sector compressed operator
relations used in the Feshbach reduction.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Fock.Commutators

theorem highSectorProjection_absorbs (n m : ℕ) (hnm : n ≤ m) (u : Fock.Space) :
    Fock.highSectorProjection n (Fock.highSectorProjection m u) = Fock.highSectorProjection m u := by
  apply lp.ext
  funext r
  simp only [Fock.highSectorProjection_apply]
  by_cases hm : m ≤ r
  · simp only [ite_eq_left hm,ite_eq_left (hnm.trans hm)]
  · simp only [ite_eq_right hm,ite_self]

theorem highSector_mem_of_succ (m : ℕ) (u : Fock.Space) (hu : u ∈ Hamiltonian.HighSectorSpace (m+1)) :
    u ∈ Hamiltonian.HighSectorSpace m := by
  apply (Hamiltonian.highSector_mem_iff m u).mpr
  have h := highSectorProjection_absorbs m (m+1) (Nat.le_succ m) u
  rw [(Hamiltonian.highSector_mem_iff (m+1) u).mp hu] at h
  exact h

theorem projectedCutoffField_ae (g : ℝ) (P : Fock.Momentum) (m : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P (m+1) Λ e u)) k =
        Fock.highSectorProjection m (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) k) -
          ((e-1+((m+1 : ℕ) : ℝ) : ℝ) : ℂ) • Fock.annihilationField (Fock.Core.numberLift u) k := by
  let c : ℂ := ((e-1+((m+1 : ℕ) : ℝ) : ℝ) : ℂ)
  have he : Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P (m+1) Λ e u)) =
      (Fock.highSectorProjection m).compLp (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u))) -
        c • Fock.annihilationField (Fock.Core.numberLift u) := by
    simp only [coreProjectedCutoffShiftAction,map_sub,map_smul,annihilationField_core_highProjection,c]
  filter_upwards [Lp.coeFn_sub
    ((Fock.highSectorProjection m).compLp (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u))))
    (c • Fock.annihilationField (Fock.Core.numberLift u)),
    (Fock.highSectorProjection m).coeFn_compLp (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u))),
    Lp.coeFn_smul c (Fock.annihilationField (Fock.Core.numberLift u))] with k hs hp hc
  have hk := congrArg (fun z : Lp Fock.Space 2 (volume : Measure Fock.Momentum) => z k) he
  simp only [Pi.sub_apply,Pi.smul_apply] at hs hc
  exact hk.trans (hs.trans (congrArg₂ (fun x y : Fock.Space => x-y) hp hc))

def projectedCutoffShiftField (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain) :
    Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P n Λ e u)) -
    Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)

theorem projectedCutoffShiftField_ae (g : ℝ) (P : Fock.Momentum) (n : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), projectedCutoffShiftField g P n Λ e u k =
      Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P n Λ e u)) k -
        Interaction.cutoffFormFactorL2 g Λ.val Λ.property k • (u : Fock.Space) := by
  filter_upwards [Lp.coeFn_sub
    (Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P n Λ e u)))
    (Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)),
    Analysis.L2.tensorEmbedding_ae volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space)] with k hs ht
  have he : projectedCutoffShiftField g P n Λ e u k =
      Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P n Λ e u)) k -
        Analysis.L2.tensorEmbedding volume (Interaction.cutoffFormFactorL2 g Λ.val Λ.property) (u : Fock.Space) k := hs
  exact he.trans (congrArg (fun z : Fock.Space =>
    Fock.annihilationField (Fock.Core.numberLift (coreProjectedCutoffShiftAction g P n Λ e u)) k-z) ht)

theorem projectedCutoffShiftField_graph (g : ℝ) (P : Fock.Momentum) (m : ℕ)
    (Λ : Analysis.PositiveCutoff) (e : ℝ) (u : Fock.Core.domain)
    (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace (m+1)) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∃ q r : Hamiltonian.HighSectorSpace m,
      (q : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k ∧
      (r : Fock.Space) = projectedCutoffShiftField g P (m+1) Λ e u k ∧
      (q,r) ∈ (LinearPMap.shift (Hamiltonian.compressed g (P-k) m (some Λ))
        ((e-1+(m : ℝ) : ℝ) : ℂ)).graph := by
  have hfixU : Fock.highSectorProjection m (u : Fock.Space) = (u : Fock.Space) :=
    (Hamiltonian.highSector_mem_iff m _).mp (highSector_mem_of_succ m _ hu)
  have hscalar : ((e-1+((m+1 : ℕ) : ℝ) : ℝ) : ℂ) = ((e-1+(m : ℝ) : ℝ) : ℂ) + 1 := by
    push_cast
    ring
  filter_upwards [annihilationField_core_ae u,annihilationField_high_core_ae m u hu,
    cutoffShiftField_graph g P Λ u,cutoffShiftField_ae g P Λ u,
    projectedCutoffField_ae g P m Λ e u,projectedCutoffShiftField_ae g P (m+1) Λ e u]
      with k hcore hhigh hcut hcutval hproj hresult
  let v : Fock.Core.domain := ⟨Fock.annihilationField (Fock.Core.numberLift u) k,hcore⟩
  have hv : (v : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k := rfl
  have hvhigh : (v : Fock.Space) ∈ Hamiltonian.HighSectorSpace m := hhigh
  have hfixV : Fock.highSectorProjection m (Fock.annihilationField (Fock.Core.numberLift u) k) =
      Fock.annihilationField (Fock.Core.numberLift u) k := (Hamiltonian.highSector_mem_iff m _).mp hhigh
  have haction := (Hamiltonian.cutoff g (P-k) Λ).mem_graph_snd_inj hcut
    (cutoffHamiltonian_core_graph g (P-k) Λ v) hv.symm
  have hproject : Fock.highSectorProjection m (coreCutoffAction g (P-k) Λ v) =
      Fock.highSectorProjection m (Fock.annihilationField (Fock.Core.numberLift (coreCutoffActionCore g P Λ u)) k) -
        Fock.annihilationField (Fock.Core.numberLift u) k - Interaction.cutoffFormFactorL2 g Λ.val Λ.property k • (u : Fock.Space) := by
    rw [← haction,hcutval,map_sub,map_sub,map_smul,hfixV,hfixU]
  let q : Hamiltonian.HighSectorSpace m := ⟨(v : Fock.Space),hvhigh⟩
  let r := compressedCutoffShiftCoreOutput g (P-k) m Λ e v hvhigh
  have hr : projectedCutoffShiftField g P (m+1) Λ e u k = (r : Fock.Space) := by
    rw [hresult,hproj]
    change _ = Fock.highSectorProjection m (coreCutoffAction g (P-k) Λ v) -
      ((e-1+(m : ℝ) : ℝ) : ℂ) • (v : Fock.Space)
    rw [hproject,hv,hscalar,add_smul,one_smul]
    abel
  exact ⟨q,r,hv,hr.symm,compressedCutoffShift_core_graph g (P-k) m Λ e v hvhigh⟩

/-- Annihilation from the nonvacuum sectors gives the uncompressed cutoff graph. -/
theorem projectedCutoff_one_graph (g : ℝ) (p : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (e : ℝ) (u : Fock.Core.domain) (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace 1) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum),
      (Fock.annihilationField (Fock.Core.numberLift u) k,projectedCutoffShiftField g (-p) 1 Λ e u k) ∈
        (LinearPMap.shift (Hamiltonian.cutoff g (-(p+k)) Λ) ((e-1 : ℝ) : ℂ)).graph := by
  filter_upwards [projectedCutoffShiftField_graph g (-p) 0 Λ e u hu] with k hk
  obtain ⟨q,r,hq,hr,hgraph⟩ := hk
  simp only [Nat.cast_zero] at hgraph
  have h := (compressed_zero_shift_graph_iff g (-p-k) (some Λ) ((e-1+(0 : ℝ) : ℝ) : ℂ) q r).mp hgraph
  have hP : -p-k = -(p+k) := by abel
  rw [hq, hr, hP] at h
  change (Fock.annihilationField (Fock.Core.numberLift u) k,
    projectedCutoffShiftField g (-p) 1 Λ e u k) ∈
    (LinearPMap.shift (Hamiltonian.cutoff g (-(p+k)) Λ)
      ((e-1+(0 : ℝ) : ℝ) : ℂ)).graph at h
  simpa only [add_zero] using h

/-- Annihilation from sectors at least two gives the nonvacuum compressed graph. -/
theorem projectedCutoff_two_graph (g : ℝ) (p : Fock.Momentum) (Λ : Analysis.PositiveCutoff)
    (e : ℝ) (u : Fock.Core.domain) (hu : (u : Fock.Space) ∈ Hamiltonian.HighSectorSpace 2) :
    ∀ᵐ k ∂(volume : Measure Fock.Momentum), ∃ q r : Hamiltonian.HighSectorSpace 1,
      (q : Fock.Space) = Fock.annihilationField (Fock.Core.numberLift u) k ∧
      (r : Fock.Space) = projectedCutoffShiftField g (-p) 2 Λ e u k ∧
      (q,r) ∈ (LinearPMap.shift (Hamiltonian.compressed g (-(p+k)) 1 (some Λ)) (e : ℂ)).graph := by
  filter_upwards [projectedCutoffShiftField_graph g (-p) 1 Λ e u hu] with k hk
  obtain ⟨q,r,hq,hr,hgraph⟩ := hk
  have hP : -p-k = -(p+k) := by abel
  have hc : ((e-1+(1 : ℝ) : ℝ) : ℂ) = (e : ℂ) := by rw [sub_add_cancel]
  rw [hP] at hgraph
  simp only [Nat.cast_one] at hgraph
  rw [hc] at hgraph
  have hr' : (r : Fock.Space) = projectedCutoffShiftField g (-p) 2 Λ e u k := by
    change (r : Fock.Space) = projectedCutoffShiftField g (-p) (1+1) Λ e u k
    exact hr
  exact ⟨q,r,hq,hr',hgraph⟩

end WeakCoupling.Fock.Commutators
