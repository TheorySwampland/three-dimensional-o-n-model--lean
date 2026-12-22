module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.History

/-! Integrate one absolute holding time at a time, keeping only the present table. The primitives commute even when two words revisit the same vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}

def primitive (a : I) (F : (I → ℝ) → ℝ≥0∞) (q : I → ℝ) :=
  ∫⁻ t in Set.Ioo 0 (q a), F (Function.update q a t)

def integrate : List I → ((I → ℝ) → ℝ≥0∞) → (I → ℝ) → ℝ≥0∞
  | [], F => F
  | a :: v, F => primitive a (integrate v F)

theorem measurable_primitive (a : I) (hf : Measurable F) : Measurable (primitive a F) :=
  by
    have hm := (measurable_hold a (f := fun h => F (h 0))
      (hf.comp (measurable_pi_apply 0))).comp
        (show Measurable (@initial I) from Measurable.of_eval fun _ => measurable_id)
    unfold primitive
    simpa only [Function.comp_def,hold,record_zero,initial] using hm

theorem measurable_change (a : I) (q : I → ℝ) :
    Measurable (Function.update q a) := by
  simpa only [Function.comp_def,record_zero,initial] using
    (measurable_pi_apply 0).comp (measurable_record_at a (initial q))

theorem measurable_integrate (u : List I) (hf : Measurable F) : Measurable (integrate u F) := by
  induction u with
  | nil => exact hf
  | cons a u ih => exact measurable_primitive a ih

theorem primitive_comm (a b : I) (hf : Measurable F) :
    primitive a (primitive b F) = primitive b (primitive a F) := by
  by_cases he : a = b
  · rw [he]
  funext q
  have hm : Measurable (fun p : ℝ × ℝ => Function.update (Function.update q a p.1) b p.2) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = b
    · subst i
      simp only [Function.update_self]
      exact measurable_snd
    simp only [Function.update_of_ne hi]
    by_cases h : i = a
    · subst i
      simp only [Function.update_self]
      exact measurable_fst
    simp only [Function.update_of_ne h]
    exact measurable_const
  simp only [primitive,Function.update_of_ne he,Function.update_of_ne (Ne.symm he)]
  rw [lintegral_lintegral_swap (f := fun s t => F (Function.update (Function.update q a s) b t))
    (hf.comp hm).aemeasurable]
  simp_rw [Function.update_comm he]

theorem integrate_primitive (u : List I) (a : I) (hf : Measurable F) :
    integrate u (primitive a F) = primitive a (integrate u F) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [integrate,integrate,ih,primitive_comm _ _ (measurable_integrate _ hf)]

theorem integrate_comm (u v : List I) (hf : Measurable F) :
    integrate u (integrate v F) = integrate v (integrate u F) := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [integrate,integrate,integrate_primitive _ _ (measurable_integrate _ hf),ih]

theorem integrate_smul (u : List I) (hf : Measurable F) (c : ℝ≥0∞) (q : I → ℝ) :
    integrate u (fun r => c * F r) q = c * integrate u F q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [integrate,integrate,primitive,primitive]
    simp_rw [ih]
    exact lintegral_const_mul _ ((measurable_integrate _ hf).comp
      (measurable_change a q))

theorem integrate_sum {α : Type*} [Countable α] {f : α → (I → ℝ) → ℝ≥0∞}
    (u : List I) (hf : ∀ x, Measurable (f x)) (q : I → ℝ) :
    integrate u (fun r => ∑' x, f x r) q = ∑' x, integrate u (f x) q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [integrate,primitive,ih]
    exact lintegral_tsum (f := fun x t => integrate u (f x) (Function.update q a t)) fun x =>
      ((measurable_integrate u (hf x)).comp
      (measurable_change a q)).aemeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
