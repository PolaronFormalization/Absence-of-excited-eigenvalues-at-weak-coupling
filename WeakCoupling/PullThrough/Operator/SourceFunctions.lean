module

public import WeakCoupling.PullThrough.Operator.RegularSourceLimit
public import WeakCoupling.Fock.Commutators.ProjectedCore

/-!
# Representatives of the regular-source terms

Global measurable representatives are chosen for the terms on the right side of the
regular-source identity. Their physical and energy-space realizations agree almost
everywhere.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
namespace WeakCoupling.PullThrough.Operator

variable (m : ℕ) (e : ℝ) (p : Fock.Momentum) (he : e ∈ Set.Icc (-1/4 : ℝ) 0)
    (g : ℝ) (hg : |g| ≤ 1) (hs : Resolvent.Auxiliary.resolventConstant*|g| ≤ 1/2)
    (F : Fock.NumberFormSpace) (hF : Fock.numberFormEmbedding F ∈ Hamiltonian.HighSectorSpace (m+1))

def sourceFunction (k : Fock.Momentum) : Hamiltonian.HighSectorSpace m :=
  Hamiltonian.highSectorProject m (Fock.annihilationField F k) - (Froehlich.Signed.formFactor g k : ℂ) •
    Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space)

def responseFunction (k : Fock.Momentum) : Fock.Space :=
  (Resolvent.Auxiliary.resolvent m e (p+k) he g hg hs (sourceFunction m e p he g hg hs F hF k) : Fock.Space)

theorem sourceFunction_physical_ae :
    ∀ᵐ k ∂volume, (sourceFunction m e p he g hg hs F hF k : Fock.Space) =
      Fock.annihilationField F k - (Froehlich.Signed.formFactor g k : ℂ) •
        (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) := by
  have hU : Fock.highSectorProjection m
      (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) =
      (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) :=
    (Hamiltonian.highSector_mem_iff m _).mp (Fock.Commutators.highSector_mem_of_succ m _
      (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩).property)
  filter_upwards [annihilationField_mem_high_of_number_high m F hF] with k hk
  change Fock.highSectorProjection m (Fock.annihilationField F k) - (Froehlich.Signed.formFactor g k : ℂ) •
    Fock.highSectorProjection m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) = _
  rw [(Hamiltonian.highSector_mem_iff m _).mp hk,hU]

theorem localInverseField_response_ae (hm : m+1 ≤ 2)
    (K : Set Fock.Momentum) (hK : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (R : ℝ) (hKR : ∀ k ∈ K, ‖k‖ ≤ R) :
    (Hamiltonian.HighSectorSpace m).subtypeL.compLp
      (localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK hKb
        (localSource m K F
          (Hamiltonian.highSectorProject m (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space))
          (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR)))
        =ᵐ[volume.restrict K] responseFunction m e p he g hg hs F hF := by
  let U := Hamiltonian.highSectorProject m
    (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space)
  let V := localSource m K F U (fun k => (Froehlich.Signed.formFactor g k : ℂ))
    (regularSource_local_formFactor_memLp g K hK R hKR)
  have hinput : V =ᵐ[volume.restrict K] sourceFunction m e p he g hg hs F hF := by
    have hU : (U : Fock.Space) =
        (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩ : Fock.Space) :=
      (Hamiltonian.highSector_mem_iff m _).mp (Fock.Commutators.highSector_mem_of_succ m _
        (Resolvent.Auxiliary.resolvent (m+1) e p he g hg hs ⟨Fock.numberFormEmbedding F,hF⟩).property)
    filter_upwards [localSource_physical m K F hF U
        (fun k => (Froehlich.Signed.formFactor g k : ℂ)) (regularSource_local_formFactor_memLp g K hK R hKR),
      ae_restrict_of_ae (s := K) (sourceFunction_physical_ae m e p he g hg hs F hF)] with k hk hr
    apply Subtype.ext
    exact hk.trans (by rw [hU]; exact hr.symm)
  let A := localSingularInverseField m e p ((Nat.le_succ m).trans hm) he g hg hs K hK hKb V
  filter_upwards [(Hamiltonian.HighSectorSpace m).subtypeL.coeFn_compLp A,
    localSingularInverseField_ae m e p ((Nat.le_succ m).trans hm) he g hg hs K hK hKb V,hinput]
    with k hi ha hv
  change (Hamiltonian.HighSectorSpace m).subtypeL.compLp A k = _
  rw [hi,ha,hv]
  rfl

end WeakCoupling.PullThrough.Operator
