module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Commute
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Restoring decaying factors preserves a uniform summable bound -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset

variable {ι E U : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : ι} {q : ℝ} {b : (ι → ℕ) → ℝ} {f : (ι → ℕ) → U → E} {g : (ι → ℕ) → E}

theorem norm_restore_le (i : ι) (hq : 0 ≤ q) (hb : ∀ n, ‖g n‖ ≤ b n) (n : ι → ℕ) :
    ‖restore i q g n‖ ≤ restore i q b n := by
  unfold restore
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq _),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb _) (pow_nonneg hq _)

theorem norm_le_restore (hq : 0 ≤ q) (hb : ∀ n, ‖D i q g n‖ ≤ b n) (n : ι → ℕ) :
    ‖g n‖ ≤ restore i q b n := by
  simpa only [restore_D] using norm_restore_le i hq hb n

theorem D_eval (i : ι) (q : ℝ) (f : (ι → ℕ) → U → E) (n : ι → ℕ) (u : U) :
    D i q (fun m => f m u) n = D i q f n u := by
  by_cases hn : 0 < n i <;> simp [D_apply,hn]

theorem applyList_eval (a : List (ι × ℝ)) (f : (ι → ℕ) → U → E) (n : ι → ℕ) (u : U) :
    applyList a (fun m => f m u) n = applyList a f n u := by
  induction a generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [applyList_cons,applyList_cons,← D_eval]
    exact congrArg (fun g => D x.1 x.2 g n) (funext ih)

variable [Fintype ι]

theorem summable_norm_of_D (hq : 0 ≤ q) (hq' : q < 1)
    (h : Summable (fun n => ‖D i q g n‖)) : Summable (fun n => ‖g n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_le_restore (i := i) hq (fun _ => le_rfl)) (hasSum_restore i hq hq' h).summable

theorem dominated_of_D (hq : 0 ≤ q) (hq' : q < 1)
    (h : Dominated (D i q f)) : Dominated f := by
  obtain ⟨b,hb,hu⟩ := h
  refine ⟨_,(hasSum_restore i hq hq' hb).summable,?_⟩
  intro n u
  exact norm_le_restore (g := fun m => f m u) (i := i) hq
    (fun m => (congrArg norm (D_eval i q f m u)).trans_le (hu m u)) n

theorem dominated_of_applyList (a : List (ι × ℝ))
    (ha : ∀ z ∈ a, 0 ≤ z.2 ∧ z.2 < 1) (h : Dominated (applyList a f)) :
    Dominated f := by
  induction a with
  | nil => exact h
  | cons z zs ih =>
    have hz := ha z (List.mem_cons_self)
    exact ih (fun y hy => ha y (List.mem_cons_of_mem _ hy))
      (dominated_of_D (i := z.1) hz.1 hz.2 h)
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
