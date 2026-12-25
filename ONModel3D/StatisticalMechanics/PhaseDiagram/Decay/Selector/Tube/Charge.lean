module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! Charges for the copies of one label, non-gaussianity/plateau/prism.md. Finitely many
points are joined at every scale, and the charges of all the components at all scales are
different from zero, with a prescribed total. Three charges suffice. The pairs
are joined one after the other in the order of their distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset
open scoped Classical in
/-- The sum of the charges of a class. -/
def load {V A : Type*} [Fintype V] [AddCommMonoid A] (S : Setoid V) (c : V → A) (i : V) : A :=
  ∑ j with S i j, c j

variable {V : Type*} [Fintype V] {q : ℕ}

/-- Nonzero charges with a prescribed nonzero sum. -/
theorem exists_split (hq : 3 ≤ q) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {p : ZMod q}
    (hp : p ≠ 0) : ∃ f : ι → ZMod q, (∀ i, f i ≠ 0) ∧ ∑ i ∈ s, f i = p := by
  classical
  have : Fact (1 < q) := ⟨by omega⟩
  have h1 : (1 : ZMod q) ≠ -1 := fun h => by
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 q).mp h2)
    omega
  induction hs using Finset.Nonempty.cons_induction generalizing p with
  | singleton a => exact ⟨fun _ => p, fun _ => hp, by simp⟩
  | cons a s ha hs ih =>
    obtain ⟨x, hx, hxp⟩ : ∃ x : ZMod q, x ≠ 0 ∧ x ≠ p := by
      by_cases h : p = 1
      · exact ⟨-1, neg_ne_zero.mpr one_ne_zero, h ▸ h1.symm⟩
      · exact ⟨1, one_ne_zero, Ne.symm h⟩
    obtain ⟨f, hf, hs⟩ := ih (sub_ne_zero.mpr hxp.symm)
    refine ⟨Function.update f a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simpa using hx
      · simpa [h] using hf i
    · rw [sum_cons, Function.update_self, sum_congr rfl fun i hi =>
        Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _, hs, add_sub_cancel]

/-- Charges of the classes of a coarse relation are split over the classes of a finer one. -/
theorem exists_refine (hq : 3 ≤ q) {S T : Setoid V} (hST : S ≤ T) {P : V → ZMod q}
    (hP : ∀ i j, T i j → P i = P j) (h0 : ∀ i, P i ≠ 0) :
    ∃ Q : V → ZMod q, (∀ i j, S i j → Q i = Q j) ∧ (∀ i, Q i ≠ 0) ∧
      ∀ c, (∀ i, load S c i = Q i) → ∀ i, load T c i = P i := by
  classical
  let rep (i : V) : V := (Quotient.mk S i).out
  let top (i : V) : V := (Quotient.mk T i).out
  have hr (i : V) : S (rep i) i := Quotient.exact (Quotient.out_eq (Quotient.mk S i))
  have ht (i : V) : T (top i) i := Quotient.exact (Quotient.out_eq (Quotient.mk T i))
  have hrr {i j : V} (h : S i j) : rep i = rep j := congrArg Quotient.out (Quotient.sound h)
  have htt {i j : V} (h : T i j) : top i = top j := congrArg Quotient.out (Quotient.sound h)
  let B (i : V) : Finset V := univ.filter fun t => rep t = t ∧ T i t
  have hB (i : V) : (B i).Nonempty := ⟨rep i, by
    simp only [B, mem_filter_univ]
    exact ⟨hrr (hr i), T.symm (hST (hr i))⟩⟩
  choose f hf hs using fun i => exists_split hq (hB i) (h0 i)
  refine ⟨fun j => f (top j) (rep j), fun i j h => by simp only [hrr h, htt (hST h)],
    fun j => hf _ _, fun c hc i => ?_⟩
  have hBi : B (top i) = B i := by
    ext t
    simp only [B, mem_filter_univ]
    exact and_congr_right fun _ => ⟨T.trans (T.symm (ht i)), T.trans (ht i)⟩
  rw [hP i (top i) (T.symm (ht i)), ← hs (top i), hBi, load,
    ← sum_fiberwise_of_maps_to (g := rep) (t := B i) (fun j hj => by
      simp only [B, mem_filter_univ] at hj ⊢
      exact ⟨hrr (hr j), T.trans hj (T.symm (hST (hr j)))⟩)]
  refine sum_congr rfl fun t hB => ?_
  simp only [B, mem_filter_univ] at hB
  rw [htt hB.2]
  have hq := hc t
  simp only [load, hB.1] at hq
  rw [← hq, filter_filter]
  refine sum_congr (filter_congr fun j _ => ⟨fun h => ?_, fun h => ⟨T.trans hB.2 (hST h), ?_⟩⟩)
    fun _ _ => rfl
  · exact h.2 ▸ hr j
  · rw [← hrr h, hB.1]

/-- Charges for an increasing sequence of relations. -/
theorem exists_sequence (hq : 3 ≤ q) {S : ℕ → Setoid V} (hS : Monotone S)
    (h0 : ∀ i j, S 0 i j → i = j) (k : ℕ) {P : V → ZMod q} (hP : ∀ i j, S k i j → P i = P j)
    (hn : ∀ i, P i ≠ 0) :
    ∃ c : V → ZMod q, (∀ i, load (S k) c i = P i) ∧ ∀ l ≤ k, ∀ i, load (S l) c i ≠ 0 := by
  classical
  induction k generalizing P with
  | zero =>
    have h (i : V) : load (S 0) P i = P i := by
      rw [load, show (univ.filter fun j => S 0 i j) = {i} from by
        ext j
        simp only [mem_filter_univ, mem_singleton]
        exact ⟨fun h => (h0 i j h).symm, fun h => h ▸ (S 0).refl i⟩, sum_singleton]
    exact ⟨P, h, fun l hl i => by rw [Nat.le_zero.mp hl, h]; exact hn i⟩
  | succ k ih =>
    obtain ⟨Q, h1, h2, h3⟩ := exists_refine hq (hS k.le_succ) hP hn
    obtain ⟨c, h4, h5⟩ := ih h1 h2
    refine ⟨c, h3 c h4, fun l hl i => ?_⟩
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · exact h5 l (Nat.lt_succ_iff.mp hl) i
    · rw [h3 c h4]; exact hn i

/-- The distances of all pairs in an arbitrary order. -/
def lengths (d : V → V → ℝ) (l : Fin (Fintype.card (V × V))) : ℝ :=
  d ((Fintype.equivFin (V × V)).symm l).1 ((Fintype.equivFin (V × V)).symm l).2

/-- All pairs in the order of their distances. -/
def pairs (d : V → V → ℝ) (k : Fin (Fintype.card (V × V))) : V × V :=
  (Fintype.equivFin (V × V)).symm (Tuple.sort (lengths d) k)

theorem pairs_mono (d : V → V → ℝ) {k l : Fin (Fintype.card (V × V))} (h : k ≤ l) :
    d (pairs d k).1 (pairs d k).2 ≤ d (pairs d l).1 (pairs d l).2 :=
  Tuple.monotone_sort (lengths d) h

theorem exists_pair (d : V → V → ℝ) (x : V × V) : ∃ k, pairs d k = x :=
  ⟨(Tuple.sort (lengths d)).symm (Fintype.equivFin (V × V) x), by
    rw [pairs, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

/-- The components after the first `k` pairs have been joined. -/
def stage (d : V → V → ℝ) (k : ℕ) : Setoid V :=
  Relation.EqvGen.setoid fun i j => ∃ l, l.val < k ∧ pairs d l = (i, j)

theorem stage_mono (d : V → V → ℝ) : Monotone (stage d) := fun _ _ h i j hij =>
  Relation.EqvGen.mono (fun _ _ ⟨l, h₁, h₂⟩ => ⟨l, h₁.trans_le h, h₂⟩) i j hij

theorem stage_zero (d : V → V → ℝ) (i j : V) (h : stage d 0 i j) : i = j := by
  induction h with
  | rel _ _ h => exact absurd h.choose_spec.1 (Nat.not_lt_zero _)
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

theorem stage_top (d : V → V → ℝ) (i j : V) : stage d (Fintype.card (V × V)) i j := by
  obtain ⟨k, hk⟩ := exists_pair d (i, j)
  exact .rel _ _ ⟨k, k.isLt, hk⟩

/-- Pairs in different components are at least as long as the next pair. -/
theorem le_of_stage {d : V → V → ℝ} {k : Fin (Fintype.card (V × V))} {i j : V}
    (h : ¬ stage d k i j) : d (pairs d k).1 (pairs d k).2 ≤ d i j := by
  obtain ⟨l, hl⟩ := exists_pair d (i, j)
  have h₁ : k ≤ l := not_lt.mp fun h₂ => h (.rel _ _ ⟨l, h₂, hl⟩)
  simpa [hl] using pairs_mono d h₁

theorem exists_charge (hq : 3 ≤ q) {p : ZMod q} (hp : p ≠ 0) (d : V → V → ℝ) :
    ∃ c : V → ZMod q, (∀ _ : V, ∑ j, c j = p) ∧
      ∀ k ≤ Fintype.card (V × V), ∀ i, load (stage d k) c i ≠ 0 := by
  classical
  obtain ⟨c, h₁, h₂⟩ := exists_sequence hq (stage_mono d) (stage_zero d) (Fintype.card (V × V))
    (P := fun _ => p) (fun _ _ _ => rfl) fun _ => hp
  refine ⟨c, fun i => ?_, h₂⟩
  rw [← h₁ i, load, filter_true_of_mem fun j _ => stage_top d i j]

open scoped Classical in
/-- The charges for the distances `d`. -/
def charge (p : ZMod q) (d : V → V → ℝ) : V → ZMod q :=
  if h : 3 ≤ q ∧ p ≠ 0 then (exists_charge h.1 h.2 d).choose else 0

theorem sum_charge (hq : 3 ≤ q) {p : ZMod q} (hp : p ≠ 0) (d : V → V → ℝ) [Nonempty V] :
    ∑ j, charge p d j = p := by
  rw [charge, dite_eq_left ⟨hq, hp⟩]
  exact (exists_charge hq hp d).choose_spec.1 (Classical.arbitrary V)

/-- No component of any stage is neutral. -/
theorem load_charge (hq : 3 ≤ q) {p : ZMod q} (hp : p ≠ 0) (d : V → V → ℝ) {k : ℕ}
    (hk : k ≤ Fintype.card (V × V)) (i : V) : load (stage d k) (charge p d) i ≠ 0 := by
  rw [charge, dite_eq_left ⟨hq, hp⟩]
  exact (exists_charge hq hp d).choose_spec.2 k hk i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
