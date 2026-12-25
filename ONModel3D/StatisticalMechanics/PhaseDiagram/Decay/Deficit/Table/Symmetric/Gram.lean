module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Definition
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.CardEmbedding

/-! The square sum of a partial Gram matrix of a table with at most three slots is
bounded by the operator bounds of its single slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor

theorem gram_matrix_le {α β : Type} [Fintype α] [Fintype β] {B : α → β → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ (u : α → ℝ) (t : β → ℝ), |∑ a, ∑ b, B a b * u a * t b| ≤
      δ * Real.sqrt (∑ a, u a ^ 2) * Real.sqrt (∑ b, t b ^ 2)) :
    ∑ a, ∑ a', (∑ b, B a b * B a' b) ^ 2 ≤ δ ^ 2 * ∑ a, ∑ b, B a b ^ 2 := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun a' _ => ?_
  set u : α → ℝ := fun a => ∑ b, B a b * B a' b
  set t : β → ℝ := B a'
  have key := h u t
  have e : ∑ a, ∑ b, B a b * u a * t b = ∑ a, u a ^ 2 := by
    refine sum_congr rfl fun a _ => ?_
    rw [sq]; nth_rw 2 [show u a = ∑ b, B a b * B a' b from rfl]
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  have pu : 0 ≤ ∑ a, u a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have pt : 0 ≤ ∑ b, t b ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [e, abs_of_nonneg pu] at key
  have hu := Real.sq_sqrt pu
  have ht := Real.sq_sqrt pt
  set X := Real.sqrt (∑ a, u a ^ 2)
  set Y := Real.sqrt (∑ b, t b ^ 2)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  have : X ≤ δ * Y := by
    rcases hX.eq_or_lt with c | c
    · rw [← c]; positivity
    · refine le_of_mul_le_mul_right ?_ c
      nlinarith
  change ∑ a, u a ^ 2 ≤ δ ^ 2 * ∑ b, t b ^ 2
  rw [← hu, ← ht, ← mul_pow]
  exact pow_le_pow_left₀ hX this 2

variable {ρ V : Type} [Fintype ρ] [DecidableEq ρ] [Fintype V]

omit [Fintype ρ] [DecidableEq ρ] [Fintype V] in
/-- The table index with the slots `p` taken from `u` and the others from `t`. -/
def glue (p : ρ → Prop) [DecidablePred p] (u : {a // p a} → V) (t : {a // ¬p a} → V) (a : ρ) : V :=
  if h : p a then u ⟨a, h⟩ else t ⟨a, h⟩

/-- The Gram matrix of the slots `p`, the other slots being summed. -/
def gram (p : ρ → Prop) [DecidablePred p] (A : (ρ → V) → ℝ) (u w : {a // p a} → V) : ℝ :=
  ∑ t : {a // ¬p a} → V, A (glue p u t) * A (glue p w t)

omit [DecidableEq ρ] in
theorem sum_glue [DecidableEq ρ] (p : ρ → Prop) [DecidablePred p] (f : (ρ → V) → ℝ) :
    ∑ u, ∑ t, f (glue p u t) = ∑ x, f x := by
  rw [← Fintype.sum_prod_type', ← (Equiv.piEquivPiSubtypeProd p fun _ => V).symm.sum_comp]
  rfl

theorem sum_slot (a : ρ) (A : (ρ → V) → ℝ) (f : ℝ → ℝ) :
    ∑ v, ∑ y, f (slot a A v y) = ∑ x, f (A x) := by
  rw [← Fintype.sum_prod_type', ← (Equiv.funSplitAt a V).symm.sum_comp]
  refine sum_congr rfl fun x _ => congrArg (fun z => f (A z)) ?_
  ext i
  simp only [Equiv.funSplitAt, Equiv.piSplitAt]
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem gram_empty (p : ρ → Prop) [DecidablePred p] (hp : ∀ a, ¬p a) (A : (ρ → V) → ℝ)
    (u w : {a // p a} → V) : gram p A u w = ∑ x, A x ^ 2 := by
  have : IsEmpty {a // p a} := ⟨fun a => hp a.1 a.2⟩
  rw [← sum_glue p, Fintype.sum_unique, gram, Subsingleton.elim u default,
    Subsingleton.elim w default]
  exact sum_congr rfl fun t _ => (sq _).symm

theorem gram_point_le {A : (ρ → V) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (a : ρ) (hA : OpBound a A δ) :
    ∑ u, ∑ w, gram (fun b => b = a) A u w ^ 2 ≤ δ ^ 2 * ∑ x, A x ^ 2 := by
  have e (u w : {b // b = a} → V) : gram (fun b => b = a) A u w =
      ∑ y, slot a A (u ⟨a, rfl⟩) y * slot a A (w ⟨a, rfl⟩) y := by
    refine sum_congr rfl fun t _ => ?_
    congr 2 <;>
    · ext i
      by_cases h : i = a
      · subst h; simp [glue]
      · simp [glue, h]
  simp_rw [e]
  have key := gram_matrix_le hδ hA
  rw [sum_slot a A (· ^ 2)] at key
  refine le_trans (le_of_eq ?_) key
  rw [← (Equiv.funUnique {b // b = a} V).sum_comp]
  refine sum_congr rfl fun u _ => ?_
  rw [← (Equiv.funUnique {b // b = a} V).sum_comp]
  rfl

theorem gram_rest_le {A : (ρ → V) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (a : ρ) (hA : OpBound a A δ) :
    ∑ u, ∑ w, gram (fun b => b ≠ a) A u w ^ 2 ≤ δ ^ 2 * ∑ x, A x ^ 2 := by
  have e (u w : {b // b ≠ a} → V) : gram (fun b => b ≠ a) A u w =
      ∑ v, slot a A v u * slot a A v w := by
    let E : ({b // ¬b ≠ a} → V) ≃ V :=
      ⟨fun t => t ⟨a, by simp⟩, fun v _ => v, fun t => by
        ext ⟨i, hi⟩; obtain rfl := not_not.1 hi; rfl, fun v => rfl⟩
    rw [← E.sum_comp]
    refine sum_congr rfl fun t _ => ?_
    congr 2 <;>
    · ext i
      by_cases h : i = a
      · subst h; simp [glue, E]
      · simp [glue, h]
  simp_rw [e]
  have key := gram_matrix_le (B := fun y v => slot a A v y) hδ fun u t => by
    have := hA t u
    rw [sum_comm]
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans (le_of_eq (by ring)))
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_comm (f := fun y v => slot a A v y ^ 2), sum_slot a A (· ^ 2)] at key
  exact key

/-- At most three slots split into two nonempty parts have a part with one slot. -/
theorem gram_square_le (card : Fintype.card ρ ≤ 3) {A : (ρ → V) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : ∀ a, OpBound a A δ) (p : ρ → Prop) [DecidablePred p] (hp : ∃ a, p a)
    (hn : ∃ a, ¬p a) : ∑ u, ∑ w, gram p A u w ^ 2 ≤ δ ^ 2 * ∑ x, A x ^ 2 := by
  have total := Fintype.card_subtype_compl p
  have le := Fintype.card_subtype_le p
  have : Nonempty {a // p a} := ⟨⟨_, hp.choose_spec⟩⟩
  have : Nonempty {a // ¬p a} := ⟨⟨_, hn.choose_spec⟩⟩
  have h1 : 0 < Fintype.card {a // p a} := Fintype.card_pos
  have h2 : 0 < Fintype.card {a // ¬p a} := Fintype.card_pos
  have : Fintype.card {a // p a} = 1 ∨ Fintype.card {a // ¬p a} = 1 := by omega
  rcases this with c | c
  · obtain ⟨⟨a, ha⟩, hu⟩ := Fintype.card_eq_one_iff.1 c
    obtain rfl : p = fun b => b = a := by
      ext b; exact ⟨fun h => congrArg Subtype.val (hu ⟨b, h⟩), fun h => h ▸ ha⟩
    convert gram_point_le hδ a (hA a)
  · obtain ⟨⟨a, ha⟩, hu⟩ := Fintype.card_eq_one_iff.1 c
    obtain rfl : p = fun b => b ≠ a := by
      ext b
      exact ⟨fun h e => ha (e ▸ h), fun h => by_contra fun n => h (congrArg Subtype.val (hu ⟨b, n⟩))⟩
    convert gram_rest_le hδ a (hA a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
