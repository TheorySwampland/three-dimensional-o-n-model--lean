module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic

/-! The sum over the trees on a finite set of points, built by joining two disjoint trees with
one edge, non-gaussianity/plateau/prism.md. The sum over the places of all points but one is a
product of the sums over one edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset

variable {V R : Type*} [DecidableEq V] [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
  {w w' : V → V → R}

/-- The sum over the trees on `A` of at most `n` joins of the products of the weights. -/
def trees {R : Type*} [CommSemiring R] (w : V → V → R) : ℕ → Finset V → R
  | 0, A => if A.card ≤ 1 then 1 else 0
  | n + 1, A => trees w n A +
      ∑ B ∈ A.powerset, ∑ a ∈ B, ∑ b ∈ A \ B, trees w n B * w a b * trees w n (A \ B)

theorem trees_nonneg (hw : ∀ a b, 0 ≤ w a b) (n : ℕ) (A : Finset V) : 0 ≤ trees w n A := by
  induction n generalizing A with
  | zero => rw [trees]; split_ifs; exacts [zero_le_one, le_rfl]
  | succ n ih =>
    exact add_nonneg (ih A) (sum_nonneg fun B _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (ih B) (hw a b)) (ih _))

theorem trees_mono (hw : ∀ a b, 0 ≤ w a b) (h : ∀ a b, w a b ≤ w' a b) (n : ℕ) (A : Finset V) :
    trees w n A ≤ trees w' n A := by
  have hw' (a b : V) : 0 ≤ w' a b := (hw a b).trans (h a b)
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    exact add_le_add (ih A) (sum_le_sum fun B _ => sum_le_sum fun a _ => sum_le_sum fun b _ =>
      mul_le_mul (mul_le_mul (ih B) (h a b) (hw a b) (trees_nonneg hw' n B)) (ih _)
        (trees_nonneg hw n _) (mul_nonneg (trees_nonneg hw' n B) (hw' a b)))

theorem trees_le_succ (hw : ∀ a b, 0 ≤ w a b) (n : ℕ) (A : Finset V) :
    trees w n A ≤ trees w (n + 1) A :=
  le_add_of_nonneg_right (sum_nonneg fun B _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (trees_nonneg hw n B) (hw a b)) (trees_nonneg hw n _))

theorem trees_monotone (hw : ∀ a b, 0 ≤ w a b) (A : Finset V) : Monotone fun n => trees w n A :=
  monotone_nat_of_le_succ fun n => trees_le_succ hw n A

/-- One join. -/
theorem join_le (hw : ∀ a b, 0 ≤ w a b) (n : ℕ) {B C : Finset V} (h : Disjoint B C) {a b : V}
    (ha : a ∈ B) (hb : b ∈ C) :
    trees w n B * w a b * trees w n C ≤ trees w (n + 1) (B ∪ C) := by
  have hC : (B ∪ C) \ B = C := by
    rw [union_sdiff_left, sdiff_eq_self_of_disjoint h.symm]
  have h0 (B' : Finset V) (a b : V) :
      0 ≤ trees w n B' * w a b * trees w n ((B ∪ C) \ B') :=
    mul_nonneg (mul_nonneg (trees_nonneg hw n _) (hw _ _)) (trees_nonneg hw n _)
  refine le_trans ?_ (le_add_of_nonneg_left (trees_nonneg hw n _))
  refine le_trans ?_ (single_le_sum (fun B' _ => sum_nonneg fun a _ => sum_nonneg fun b _ =>
    h0 B' a b) (mem_powerset.mpr (subset_union_left (s₁ := B) (s₂ := C))))
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun b _ => h0 B a b) ha)
  refine le_trans (le_of_eq ?_) (single_le_sum (fun b _ => h0 B a b) (hC.symm ▸ hb))
  rw [hC]

omit [PartialOrder R] [IsOrderedRing R] in
theorem trees_congr {A : Finset V} (h : ∀ a ∈ A, ∀ b ∈ A, w a b = w' a b) (n : ℕ) :
    trees w n A = trees w' n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [trees, trees, ih h]
    refine congrArg _ (sum_congr rfl fun B hB => sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_)
    have hB := mem_powerset.mp hB
    rw [ih fun a ha b hb => h a (hB ha) b (hB hb), h a (hB ha) b (mem_sdiff.mp hb).1,
      ih fun a ha b hb => h a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1]

/-- The number of trees. -/
def count (n : ℕ) (A : Finset V) : ℕ := trees (fun _ _ => 1) n A

theorem ofReal_trees {w : V → V → ℝ} (hw : ∀ a b, 0 ≤ w a b) (n : ℕ) (A : Finset V) :
    ENNReal.ofReal (trees w n A) = trees (fun a b => ENNReal.ofReal (w a b)) n A := by
  induction n generalizing A with
  | zero => rw [trees, trees]; split_ifs <;> simp
  | succ n ih =>
    have h0 (B : Finset V) (a b : V) : 0 ≤ trees w n B * w a b * trees w n (A \ B) :=
      mul_nonneg (mul_nonneg (trees_nonneg hw n _) (hw _ _)) (trees_nonneg hw n _)
    rw [trees, trees, ENNReal.ofReal_add (trees_nonneg hw n A) (sum_nonneg fun B _ =>
      sum_nonneg fun a _ => sum_nonneg fun b _ => h0 B a b), ih, ENNReal.ofReal_sum_of_nonneg
      fun B _ => sum_nonneg fun a _ => sum_nonneg fun b _ => h0 B a b]
    refine congrArg _ (sum_congr rfl fun B _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => sum_nonneg fun b _ => h0 B a b]
    refine sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => h0 B a b]
    refine sum_congr rfl fun b _ => ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (trees_nonneg hw n _) (hw _ _)),
      ENNReal.ofReal_mul (trees_nonneg hw n _), ih, ih]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
