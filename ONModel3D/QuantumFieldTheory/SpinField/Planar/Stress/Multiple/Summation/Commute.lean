module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Definition
public import Mathlib.Tactic.Abel

/-! # The order of the backward differences is immaterial -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

variable {ι E : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]

omit [Module ℝ E] in
theorem lag_comm (i j : ι) (f : (ι → ℕ) → E) :
    lag i (lag j f) = lag j (lag i f) := by
  by_cases h : i = j
  · rw [h]
  funext n
  simp only [lag,Function.update_of_ne h,Function.update_of_ne (Ne.symm h),
    Function.update_comm h]
  split_ifs <;> rfl

omit [Module ℝ E] in
theorem lag_sub (i : ι) (f g : (ι → ℕ) → E) : lag i (f-g) = lag i f - lag i g := by
  funext n
  by_cases h : 0 < n i <;> simp [lag,h]

theorem lag_smul (i : ι) (q : ℝ) (f : (ι → ℕ) → E) :
    lag i (q • f) = q • lag i f := by
  funext n
  by_cases h : 0 < n i <;> simp [lag,h]

theorem D_eq (i : ι) (q : ℝ) (f : (ι → ℕ) → E) :
    D i q f = f - q • lag i f := rfl

theorem D_comm (i j : ι) (q r : ℝ) (f : (ι → ℕ) → E) :
    D i q (D j r f) = D j r (D i q f) := by
  simp only [D_eq,lag_sub,lag_smul,smul_sub]
  rw [lag_comm i j,smul_comm q r]
  abel

theorem applyList_append (a b : List (ι × ℝ)) (f : (ι → ℕ) → E) :
    applyList (a ++ b) f = applyList a (applyList b f) := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,applyList_cons,applyList_cons x xs,ih]

theorem applyList_perm {a b : List (ι × ℝ)} (h : a.Perm b) (f : (ι → ℕ) → E) :
    applyList a f = applyList b f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [applyList_cons,ih]
  | swap x y l => exact D_comm y.1 x.1 y.2 x.2 (applyList l f)
  | trans _ _ ih ih' => exact ih.trans ih'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
