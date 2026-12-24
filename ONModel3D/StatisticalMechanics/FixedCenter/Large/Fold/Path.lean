module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Chess
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Traces as sums over cyclic paths and the word left by a complete folding,
continuity/fold-spectrum.md, section 1. The steps of a cell are read backwards
in every second cell. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open Matrix

variable {P : Type*} [Fintype P] [DecidableEq P]

theorem prod_ofFn_apply {n : ℕ} (A : Fin (n + 1) → Matrix P P ℂ) (a b : P) :
    (List.ofFn A).prod a b =
      ∑ τ : Fin n → P, ∏ k, A k (Fin.cons (α := fun _ => P) a τ k)
        (Fin.snoc (α := fun _ => P) τ b k) := by
  induction n generalizing a with
  | zero => simp [Fin.snoc]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (n + 1) => P).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.cons_snoc_eq_snoc_cons, Fin.cons_zero,
      Fin.cons_succ]

/-- The trace of a product is the sum over cyclic paths. -/
theorem trace_ofFn {n : ℕ} [NeZero n] (A : Fin n → Matrix P P ℂ) :
    trace (List.ofFn A).prod = ∑ σ : Fin n → P, ∏ k, A k (σ k) (σ (k + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => P).sum_comp, Fintype.sum_prod_type]
  simp only [trace, diag, prod_ofFn_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun τ _ =>
    Finset.prod_congr rfl fun k _ => congrArg _ ?_
  induction k using Fin.lastCases with
  | last => simp [Fin.consEquiv]
  | cast k => simp [Fin.consEquiv, Fin.coeSucc_eq_succ]

/-- The step at position `k` after folding all cells of length `L` onto the
cell which starts at `c * L`. -/
def fold {X : Type*} (A : ℕ → X → X → ℂ) (L c k : ℕ) (a b : X) : ℂ :=
  if Even (k / L) then A (c * L + k % L) a b
  else star (A (c * L + (L - 1 - k % L)) b a)

theorem prod_cell (A : ℕ → Matrix P P ℂ) (L : ℕ) :
    (List.ofFn fun k : Fin L => A k).prodᴴ = (List.ofFn fun k : Fin L => (A (L - 1 - k))ᴴ).prod := by
  rw [conjTranspose_list_prod]
  refine congrArg List.prod (List.ext_getElem (by simp) fun k h₁ h₂ => ?_)
  simp

theorem prod_mul_ofFn (A : ℕ → Matrix P P ℂ) (n L : ℕ) :
    (List.ofFn fun k : Fin (n * L) => A k).prod =
      (List.ofFn fun c : Fin n => (List.ofFn fun r : Fin L => A (c * L + r)).prod).prod := by
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  rfl

theorem prod_alternating (X Y : Matrix P P ℂ) (m : ℕ) :
    (List.ofFn fun c : Fin (2 * m) => if Even (c : ℕ) then X else Y).prod = (X * Y)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, List.ofFn_succ, List.ofFn_succ,
      List.prod_cons, List.prod_cons, pow_succ', ← mul_assoc, ← ih]
    simp only [Fin.val_zero, Even.zero, ite_true, Fin.val_succ, zero_add,
      ite_false, Nat.even_add_one, not_not, not_true_eq_false]

/-- The trace over a ring of an even number of cells is at most the trace over
one of the completely folded rings. -/
theorem trace_fold {m L : ℕ} (hm : 0 < m) (A : ℕ → Matrix P P ℂ) :
    ∃ c < 2 * m, ‖trace (List.ofFn fun k : Fin (2 * m * L) => A k).prod‖ ≤
      (trace (List.ofFn fun k : Fin (2 * m * L) =>
        (Matrix.of (fold (fun n p q => A n p q) L c k) : Matrix P P ℂ)).prod).re := by
  let C (c : ℕ) := (List.ofFn fun r : Fin L => A (c * L + r)).prod
  obtain ⟨b, hb, h⟩ := trace_chess hm (List.ofFn fun c : Fin (2 * m) => C c) List.length_ofFn
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hb
  refine ⟨c, c.2, ?_⟩
  rw [prod_mul_ofFn]
  refine h.trans_eq (congrArg (fun X : Matrix P P ℂ => (trace X).re) ?_)
  rw [← prod_alternating, prod_mul_ofFn (fun k => Matrix.of (fold (fun n p q => A n p q) L c k))]
  refine congrArg List.prod (congrArg List.ofFn (funext fun d => ?_))
  have hr (r : Fin L) : ((d : ℕ) * L + r) / L = d ∧ ((d : ℕ) * L + r) % L = r := by
    rw [mul_comm (d : ℕ)]
    exact ⟨by rw [Nat.mul_add_div r.pos, Nat.div_eq_of_lt r.2, add_zero],
      by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]⟩
  split_ifs with hd
  · refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    ext p q
    simp only [fold, (hr r).1, (hr r).2, hd, ite_true, Matrix.of_apply]
  · refine (prod_cell (fun k => A (c * L + k)) L).trans ?_
    refine congrArg List.prod (congrArg List.ofFn (funext fun r => ?_))
    ext p q
    simp only [fold, (hr r).1, (hr r).2, hd, ite_false, Matrix.of_apply, conjTranspose_apply]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
