module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Base
import Mathlib.Tactic.Linarith

/-! A single chain between two families of magnetic points. Radial
margins guarantee legality in each of the orders used by a reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

variable {A B : ℝ} {q : Sphere} {u v w : Family} {n : ℕ}

/-- Every item of the first family can coexist with every item of the second. -/
def FreePair (A B : ℝ) (v w : Family) : Prop := ∀ i j, Free A B (v.2 i) (w.2 j)

theorem FreePair.swap (h : FreePair A B v w) : FreePair A B w v := fun i j => (h j i).symm

theorem FreePair.left (h : FreePair A B u w) (g : FreePair A B v w) :
    FreePair A B (join u v) w := by
  intro i j
  cases i using Fin.addCases with
  | left i => simpa only [join,Fin.append_left] using h i j
  | right i => simpa only [join,Fin.append_right] using g i j

theorem Legal.join (hv : Legal A B v.2) (hw : Legal A B w.2) (h : FreePair A B v w) :
    Legal A B (Flow.join v w).2 := by
  have he : (Flow.join v w).2 = (Sum.elim v.2 w.2) ∘ finSumFinEquiv.symm := by
    funext i
    cases i using Fin.addCases with
    | left i => simp only [Flow.join,Fin.append_left,Function.comp_apply,finSumFinEquiv_symm_apply_castAdd,
        Sum.elim_inl]
    | right i => simp only [Flow.join,Fin.append_right,Function.comp_apply,finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr]
  rw [he]
  exact (hv.sum hw h).comp finSumFinEquiv.symm.injective

theorem legal_ring (A B : ℝ) (q : Sphere) (n : ℕ) : Legal A B (ring q n).2 := by
  cases n with
  | zero => exact fun {i} => Fin.elim0 i
  | succ n => exact fun {i j} h => absurd (Subsingleton.elim (α := Fin 1) i j) h

/-- The protected regions of the outer and inner legs lie on opposite sides
of all marked spheres. -/
structure Scene (A B : ℝ) (q : Sphere) (n : ℕ) (v w : Family) : Prop where
  outside : Plain v
  inside : Plain w
  left : Legal A B v.2
  right : Legal A B w.2
  apart : FreePair A B v w
  upper : n ≠ 0 → ∀ i, A * (q.2.val * B^(n-1)) + A * (v.2 i).last B < radius ((v.2 i).center - q.1)
  lower : n ≠ 0 → ∀ i, radius ((w.2 i).center - q.1) + A * (w.2 i).last B < q.2.val / A

/-- The outer and inner protected balls are disjoint if a sphere separates them. -/
theorem FreePair.separated {r : ℝ}
    (hv : ∀ i, r + A * (v.2 i).last B < radius ((v.2 i).center - q.1))
    (hw : ∀ i, radius ((w.2 i).center - q.1) + A * (w.2 i).last B < r) :
    FreePair A B v w := by
  intro i j
  refine Or.inl ?_
  unfold Apart
  linarith only [hv i,hw j,Mobius.radius_sub_le (v.2 i).center (w.2 j).center q.1]

namespace Scene

variable (h : Scene A B q n v w)
include h

theorem from_ring : FreePair A B (ring q n) v := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i j
    refine Or.inl ?_
    change A * (q.2.val * B^n) + A * (v.2 j).last B < radius (q.1 - (v.2 j).center)
    rw [radius_flip]
    exact h.upper (Nat.succ_ne_zero n) j

theorem to_ring : FreePair A B (ring q n) w := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    intro i j
    exact Or.inr (Or.inr (h.lower (Nat.succ_ne_zero n) j))

theorem front : Legal A B (join (join (ring q n) v) w).2 :=
  Legal.join (Legal.join (legal_ring _ _ _ _) h.left h.from_ring) h.right
    (h.to_ring.left h.apart)

theorem middle : Legal A B (join v (join (ring q n) w)).2 :=
  Legal.join h.left (Legal.join (legal_ring _ _ _ _) h.right h.to_ring)
    (h.from_ring.left h.apart.swap).swap

theorem inner (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : n ≠ 0) (i : Fin w.1) :
    Enclosed q (w.2 i).pin := by
  have h₁ := (h.lower hn i).trans_le (div_le_self q.2.property.le hA)
  have h₂ := (Item.first_le hB (w.2 i)).trans (le_mul_of_one_le_left
    (Item.last_pos hB (w.2 i)).le hA)
  have h₃ := Mobius.radius_nonneg ((w.2 i).center - q.1)
  have h₄ := Item.first_pos (w.2 i)
  have he : (w.2 i).pin.1 = (w.2 i).center := by cases w.2 i <;> rfl
  have hf : (w.2 i).pin.2.1.val = (w.2 i).first := by cases w.2 i <;> rfl
  unfold Enclosed
  rw [he,hf]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem outer (hA : 1 ≤ A) (hB : 1 ≤ B) (hn : n ≠ 0) (i : Fin v.1) :
    ¬ Enclosed q (v.2 i).pin := by
  have h₁ := h.upper hn i
  have h₂ : q.2.val ≤ A * (q.2.val * B^(n-1)) :=
    (le_mul_of_one_le_right q.2.property.le (one_le_pow₀ hB)).trans
      (le_mul_of_one_le_left (mul_pos q.2.property (pow_pos (zero_lt_one.trans_le hB) _)).le hA)
  have h₃ := mul_pos (zero_lt_one.trans_le hA) (Item.last_pos hB (v.2 i))
  have he : (v.2 i).pin.1 = (v.2 i).center := by cases v.2 i <;> rfl
  unfold Enclosed
  rw [he]
  exact fun hn' => hn'.1.not_ge
    ((h₂.trans (le_add_of_nonneg_right h₃.le)).trans h₁.le)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
