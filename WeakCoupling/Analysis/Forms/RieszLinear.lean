module

public import WeakCoupling.Analysis.Forms.Riesz

/-!
# Linear dependence of Riesz representatives

The Riesz representative of a bounded sesquilinear form depends complex-linearly and continuously on that form. Its operator norm is bounded by the form norm.
-/

@[expose] public section

noncomputable section
open scoped InnerProductSpace
namespace WeakCoupling.Analysis.Forms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem formRepresentative_add (a b : MathPhys.BoundedForm V) :
    formRepresentative (a+b) = formRepresentative a + formRepresentative b := by
  apply Eq.symm
  apply formRepresentative_unique
  intro w u
  simp only [add_apply,inner_add_right]
  rw [formRepresentative_spec,formRepresentative_spec]

theorem formRepresentative_smul (c : ℂ) (a : MathPhys.BoundedForm V) :
    formRepresentative (c • a) = c • formRepresentative a := by
  apply Eq.symm
  apply formRepresentative_unique
  intro w u
  simp only [smul_apply,inner_smul_right,smul_eq_mul]
  rw [formRepresentative_spec]

theorem formRepresentative_norm_le_opNorm (a : MathPhys.BoundedForm V) :
    ‖formRepresentative a‖ ≤ ‖a‖ := by
  apply formRepresentative_norm_le a a.opNorm_nonneg
  intro w u
  calc
    ‖a w u‖ ≤ ‖a w‖*‖u‖ := (a w).le_opNorm u
    _ ≤ (‖a‖*‖w‖)*‖u‖ := mul_le_mul_of_nonneg_right (a.le_opNorm w) (norm_nonneg u)

def formRepresentativeLinear : MathPhys.BoundedForm V →L[ℂ] (V →L[ℂ] V) :=
  ({ toFun := fun a => formRepresentative (V := V) a
     map_add' := fun a b => formRepresentative_add (V := V) a b
     map_smul' := fun c a => by simpa only [RingHom.id_apply] using formRepresentative_smul (V := V) c a } :
      MathPhys.BoundedForm V →ₗ[ℂ] (V →L[ℂ] V)).mkContinuous 1 (fun (a : MathPhys.BoundedForm V) => by
        simpa only [one_mul] using! formRepresentative_norm_le_opNorm (V := V) a)

@[simp] theorem formRepresentativeLinear_apply (a : MathPhys.BoundedForm V) :
    formRepresentativeLinear a = formRepresentative a := rfl

end WeakCoupling.Analysis.Forms