module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Basic.Real.Basic

/-! Formal test series with their coefficientwise readings and scalar Cauchy action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action

open Finset MvPowerSeries

variable {ι E : Type*} [AddCommGroup E]

/-- A formal series with coefficients in a real vector space.
The scalar action below is the Cauchy product. -/
def Series (ι E : Type*) := (ι →₀ ℕ) → E

namespace Series

instance : AddCommGroup (Series ι E) :=
  inferInstanceAs (AddCommGroup ((ι →₀ ℕ) → E))

def ofFn (x : (ι →₀ ℕ) → E) : Series ι E := x

def term (d : ι →₀ ℕ) : Series ι E →+ E where
  toFun x := x d
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem term_ofFn (x : (ι →₀ ℕ) → E) (d : ι →₀ ℕ) :
    term d (ofFn x) = x d := rfl

@[ext] theorem ext {x y : Series ι E} (h : ∀ d, term d x = term d y) : x = y :=
  funext h

variable [Module ℝ E]

def evaluate (L : E →ₗ[ℝ] ℝ) : Series ι E →+ MvPowerSeries ι ℝ where
  toFun x := fun d => L (term d x)
  map_zero' := MvPowerSeries.ext fun d => by
    change L (term d 0) = 0
    rw [map_zero,map_zero]
  map_add' x y := MvPowerSeries.ext fun d => by
    change L (term d (x+y)) = L (term d x) + L (term d y)
    rw [map_add,map_add]

theorem evaluate_coeff (L : E →ₗ[ℝ] ℝ) (x : Series ι E) (d : ι →₀ ℕ) :
    coeff d (evaluate L x) = L (term d x) := rfl

theorem detected {x y : Series ι E}
    (h : ∀ L : E →ₗ[ℝ] ℝ, evaluate L x = evaluate L y) : x = y := by
  apply ext
  intro d
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  exact congrArg (coeff d) (h L)

variable [DecidableEq ι]

instance : SMul (MvPowerSeries ι ℝ) (Series ι E) where
  smul f x := ofFn fun d => ∑ a ∈ antidiagonal d, coeff a.1 f • term a.2 x

theorem term_smul (f : MvPowerSeries ι ℝ) (x : Series ι E) (d : ι →₀ ℕ) :
    term d (f • x) = ∑ a ∈ antidiagonal d, coeff a.1 f • term a.2 x := rfl

theorem evaluate_smul (L : E →ₗ[ℝ] ℝ) (f : MvPowerSeries ι ℝ) (x : Series ι E) :
    evaluate L (f • x) = f * evaluate L x := by
  ext d
  simp only [evaluate_coeff,term_smul,coeff_mul,map_sum,map_smul,smul_eq_mul]

instance : Module (MvPowerSeries ι ℝ) (Series ι E) := by
  refine Module.ofMinimalAxioms ?_ ?_ ?_ ?_ <;> intros <;> apply detected <;> intro L
  · simp only [evaluate_smul,map_add,mul_add]
  · simp only [evaluate_smul,map_add,add_mul]
  · simp only [evaluate_smul,mul_assoc]
  · simp only [evaluate_smul,one_mul]

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action
end
