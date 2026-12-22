module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Nat.Find

/-! Finite Erdős–Szekeres selection for the two visit orders in
large-charge/jointgate.md. Ranks count the longest chains after a slot.
The two ranks together distinguish every pair of slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling

open Function OrderDual
open scoped Classical

variable {α β : Type*} [LinearOrder β] {x y : α} {f : α → ℕ} {g : α → β} {k : ℕ}

private def After (f : α → ℕ) (g : α → β) (x : α) (n : ℕ) : Prop :=
  ∃ a : Fin n → α, StrictMono (f ∘ a) ∧ StrictMono (g ∘ a) ∧
    ∀ i, f x < f (a i) ∧ g x < g (a i)

private def rank (f : α → ℕ) (g : α → β) (k : ℕ) (x : α) : ℕ :=
  Nat.findGreatest (After f g x) k

private theorem after_rank (f : α → ℕ) (g : α → β) (k : ℕ) (x : α) :
    After f g x (rank f g k x) :=
  Nat.findGreatest_spec (Nat.zero_le k)
    ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private theorem rank_lt
    (h : ¬∃ a : Fin (k+1) → α, StrictMono (f ∘ a) ∧ StrictMono (g ∘ a)) (x : α) :
    rank f g k x < k := by
  refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
  intro he
  have ha := after_rank f g k x
  rw [he] at ha
  obtain ⟨a, hf, hg, hinc⟩ := ha
  apply h
  refine ⟨Fin.cons x a, ?_, ?_⟩
  · rw [Fin.comp_cons, Fin.strictMono_cons]
    exact ⟨fun i => (hinc i).1, hf⟩
  · rw [Fin.comp_cons, Fin.strictMono_cons]
    exact ⟨fun i => (hinc i).2, hg⟩

private theorem rank_step (h : rank f g k y < k) (hf : f x < f y) (hg : g x < g y) :
    rank f g k y < rank f g k x := by
  obtain ⟨a, ha, hb, hinc⟩ := after_rank f g k y
  apply Nat.le_findGreatest (Nat.succ_le_of_lt h)
  refine ⟨Fin.cons y a, ?_, ?_, ?_⟩
  · rw [Fin.comp_cons, Fin.strictMono_cons]
    exact ⟨fun i => (hinc i).1, ha⟩
  · rw [Fin.comp_cons, Fin.strictMono_cons]
    exact ⟨fun i => (hinc i).2, hb⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨hf, hg⟩
    | succ i =>
      rw [Fin.cons_succ]
      exact ⟨hf.trans (hinc i).1, hg.trans (hinc i).2⟩

/-- Simultaneous order selection, formulated on a finite set of slots
before sorting by the first visit order. -/
theorem two_orders [Fintype α] {f g : α → ℕ} {m : ℕ} (hm : 0 < m)
    (hcard : m ^ 2 ≤ Fintype.card α) (hf : Injective f) (hg : Injective g) :
    ∃ a : Fin m → α, StrictMono (f ∘ a) ∧ (StrictMono (g ∘ a) ∨ StrictAnti (g ∘ a)) := by
  cases m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ k =>
    by_contra hn
    have hi : ¬∃ a : Fin (k+1) → α, StrictMono (f ∘ a) ∧ StrictMono (g ∘ a) :=
      fun ⟨a, ha, hb⟩ => hn ⟨a, ha, .inl hb⟩
    have hd : ¬∃ a : Fin (k+1) → α, StrictMono (f ∘ a) ∧ StrictMono ((toDual ∘ g) ∘ a) :=
      fun ⟨a, ha, hb⟩ => hn ⟨a, ha, .inr (strictMono_toDual_comp_iff.mp hb)⟩
    let label : α → Fin k × Fin k := fun i =>
      (⟨rank f g k i, rank_lt hi i⟩, ⟨rank f (toDual ∘ g) k i, rank_lt hd i⟩)
    have sep (i j : α) (hij : f i < f j) : label i ≠ label j := by
      intro he
      rcases lt_or_gt_of_ne (hg.ne (hf.ne_iff.mp hij.ne)) with h | h
      · exact (rank_step (rank_lt hi j) hij h).ne' (congrArg (fun p => p.1.val) he)
      · exact (rank_step (rank_lt hd j) hij h).ne' (congrArg (fun p => p.2.val) he)
    have hlabel : Injective label := by
      intro i j he
      rcases lt_trichotomy (f i) (f j) with h | h | h
      · exact (sep i j h he).elim
      · exact hf h
      · exact (sep j i h he.symm).elim
    have hc := hcard.trans (Fintype.card_le_of_injective _ hlabel)
    rw [Fintype.card_prod, Fintype.card_fin, pow_two, Nat.succ_mul, Nat.mul_succ] at hc
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Sampling
end
