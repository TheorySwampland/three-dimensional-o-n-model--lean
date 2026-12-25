module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Tactic

/-! The orders of the copies of one label in which the scales do not decrease away from the
label, on one side and on both sides of it, non-gaussianity/plateau/prism.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open Finset
open scoped Nat

variable {V ι : Type*} [DecidableEq V] [LinearOrder ι] {s : V → ι}

/-- The points of `S` of one scale. -/
def fibre (s : V → ι) (S : Finset V) (i : ι) : Finset V := S.filter fun v => s v = i

/-- The number of orders of `S` within the scales. -/
def orders (s : V → ι) (S : Finset V) : ℕ := ∏ i ∈ S.image s, (#(fibre s S i))!

/-- The number of orders of `S` and one further point within the scales. -/
def sided (s : V → ι) (S : Finset V) : ℕ := ∏ i ∈ S.image s, (#(fibre s S i) + 1)!

omit [DecidableEq V] in
theorem fibre_empty {S : Finset V} {i : ι} (h : i ∉ S.image s) : fibre s S i = ∅ := by
  refine filter_eq_empty_iff.mpr fun v hv he => h (mem_image.mpr ⟨v, hv, he⟩)

omit [DecidableEq V] in
theorem orders_eq {S : Finset V} {I : Finset ι} (h : S.image s ⊆ I) :
    orders s S = ∏ i ∈ I, (#(fibre s S i))! :=
  prod_subset h fun i _ hi => by rw [fibre_empty hi]; rfl

omit [DecidableEq V] in
theorem sided_eq {S : Finset V} {I : Finset ι} (h : S.image s ⊆ I) :
    sided s S = ∏ i ∈ I, (#(fibre s S i) + 1)! :=
  prod_subset h fun i _ hi => by rw [fibre_empty hi]; rfl

theorem fibre_insert {S : Finset V} {v : V} (hv : v ∉ S) (i : ι) :
    #(fibre s (insert v S) i) = #(fibre s S i) + if i = s v then 1 else 0 := by
  rw [fibre, filter_insert]
  by_cases h : s v = i
  · rw [ite_eq_left h, ite_eq_left h.symm, card_insert_of_notMem fun h' => hv (mem_filter.mp h').1]
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rfl

theorem orders_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    orders s (insert v S) = (#(fibre s S (s v)) + 1) * orders s S := by
  have h : S.image s ⊆ (insert v S).image s := image_subset_image (subset_insert v S)
  have hm : s v ∈ (insert v S).image s := mem_image_of_mem s (mem_insert_self v S)
  rw [orders, orders_eq h, ← mul_prod_erase _ _ hm, ← mul_prod_erase _ (fun i => (#(fibre s S i))!) hm,
    fibre_insert hv, ite_eq_left rfl, Nat.factorial_succ, ← mul_assoc]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [fibre_insert hv, ite_eq_right (ne_of_mem_erase hi), add_zero]

theorem sided_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    sided s (insert v S) = (#(fibre s S (s v)) + 2) * sided s S := by
  have h : S.image s ⊆ (insert v S).image s := image_subset_image (subset_insert v S)
  have hm : s v ∈ (insert v S).image s := mem_image_of_mem s (mem_insert_self v S)
  rw [sided, sided_eq h, ← mul_prod_erase _ _ hm, ← mul_prod_erase _ (fun i => (#(fibre s S i) + 1)!) hm,
    fibre_insert hv, ite_eq_left rfl, Nat.factorial_succ (#(fibre s S (s v)) + 1), ← mul_assoc]
  refine congrArg _ (prod_congr rfl fun i hi => ?_)
  rw [fibre_insert hv, ite_eq_right (ne_of_mem_erase hi), add_zero]

/-- Distributing the copies over the two sides of the label. -/
theorem sum_orders (S : Finset V) :
    ∑ A ∈ S.powerset, orders s A * orders s (S \ A) = sided s S := by
  induction S using Finset.induction_on with
  | empty => simp [orders, sided]
  | insert v S hv ih =>
    rw [sum_powerset_insert hv, sided_insert hv, ← ih, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun A hA => ?_
    have hAS := mem_powerset.mp hA
    have hvA : v ∉ A := fun h => hv (hAS h)
    have h1 : insert v S \ A = insert v (S \ A) := insert_sdiff_of_notMem S hvA
    have h2 : insert v S \ insert v A = S \ A := by
      ext u
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨rfl | h, h'⟩
        · exact absurd (.inl rfl) h'
        · exact ⟨h, fun h'' => h' (.inr h'')⟩
      · rintro ⟨h, h'⟩
        exact ⟨.inr h, fun h'' => h''.elim (fun e => hv (e ▸ h)) h'⟩
    have h3 : #(fibre s A (s v)) + #(fibre s (S \ A) (s v)) = #(fibre s S (s v)) := by
      rw [fibre, fibre, fibre, ← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff),
        ← filter_union, union_sdiff_of_subset hAS]
    rw [h1, h2, orders_insert hvA, orders_insert (fun h => hv (mem_sdiff.mp h).1), ← h3]
    ring

/-- All orders of a set of `n` points. -/
def tours : ℕ → Finset V → Finset (List V)
  | 0, _ => {[]}
  | n + 1, S => S.biUnion fun v => (tours n (S.erase v)).image (List.cons v)

/-- The sum over all orders, by the first point. -/
theorem sum_tours {M : Type*} [AddCommMonoid M] (n : ℕ) (S : Finset V) (f : List V → M) :
    ∑ l ∈ tours (n + 1) S, f l = ∑ v ∈ S, ∑ l ∈ tours n (S.erase v), f (v :: l) := by
  rw [tours, sum_biUnion]
  · exact sum_congr rfl fun v _ => sum_image fun l _ l' _ h => (List.cons.inj h).2
  · intro v _ v' _ hne
    refine disjoint_left.mpr fun l hl hl' => hne ?_
    obtain ⟨m, _, rfl⟩ := mem_image.mp hl
    obtain ⟨m', _, h⟩ := mem_image.mp hl'
    exact (List.cons.inj h).1.symm

theorem mem_tours {n : ℕ} {S : Finset V} (hn : #S = n) {l : List V} (hl : l ∈ tours n S) :
    l.length = n ∧ ∀ u, u ∈ l ↔ u ∈ S := by
  induction n generalizing S l with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    obtain rfl := mem_singleton.mp hl
    simp
  | succ n ih =>
    obtain ⟨v, hv, hl⟩ := mem_biUnion.mp hl
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hl
    obtain ⟨h1, h2⟩ := ih (by rw [card_erase_of_mem hv, hn]; rfl) hm
    refine ⟨by rw [List.length_cons, h1], fun u => ?_⟩
    rw [List.mem_cons, h2, mem_erase]
    constructor
    · rintro (rfl | h)
      exacts [hv, h.2]
    · intro h
      by_cases huv : u = v
      · exact .inl huv
      · exact .inr ⟨huv, h⟩

/-- The number of orders in which the scales do not increase. -/
theorem card_sorted (n : ℕ) (S : Finset V) (hn : #S = n) :
    #{l ∈ tours n S | (l.map s).IsChain (· ≥ ·)} = orders s S := by
  induction n generalizing S with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    rw [tours, filter_singleton]
    simp [orders]
  | succ n ih =>
    have hS : S.Nonempty := card_pos.mp (by omega)
    set i := (S.image s).max' (hS.image s) with hi
    have hmax : ∀ u ∈ S, s u ≤ i := fun u hu => le_max' _ _ (mem_image_of_mem s hu)
    have hcard : ∀ v ∈ S, #(S.erase v) = n := fun v hv => by rw [card_erase_of_mem hv, hn]; rfl
    have h1 (v) (hv : v ∈ S) : ∑ l ∈ tours n (S.erase v),
        (if ((v :: l).map s).IsChain (· ≥ ·) then 1 else 0) =
          if s v = i then orders s (S.erase v) else 0 := by
      by_cases hvi : s v = i
      · rw [ite_eq_left hvi, ← ih _ (hcard v hv), card_filter]
        refine sum_congr rfl fun l hl => ?_
        congr 1
        rw [List.map_cons, List.isChain_iff_pairwise, List.pairwise_cons, ← List.isChain_iff_pairwise]
        refine propext (and_iff_right fun b hb => ?_)
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        rw [hvi]
        exact hmax u (mem_of_mem_erase (((mem_tours (hcard v hv) hl).2 u).mp hu))
      · rw [ite_eq_right hvi]
        refine sum_eq_zero fun l hl => ite_eq_right fun h => hvi ?_
        rw [List.map_cons, List.isChain_iff_pairwise, List.pairwise_cons] at h
        obtain ⟨u, hu, hui⟩ := mem_image.mp (max'_mem _ (hS.image s))
        refine le_antisymm (hmax v hv) ?_
        by_cases huv : u = v
        · rw [hi, ← hui, huv]
        · rw [hi, ← hui]
          exact h.1 _ (List.mem_map_of_mem (((mem_tours (hcard v hv) hl).2 u).mpr
            (mem_erase.mpr ⟨huv, hu⟩)))
    rw [card_filter, sum_tours, sum_congr rfl h1, ← sum_filter]
    have h2 : ∀ v ∈ S.filter (fun v => s v = i),
        #(fibre s S i) * orders s (S.erase v) = orders s S := fun v hv => by
      obtain ⟨hv, hvi⟩ := mem_filter.mp hv
      have h3 := orders_insert (s := s) (notMem_erase v S)
      rw [insert_erase hv] at h3
      have h4 := fibre_insert (s := s) (notMem_erase v S) i
      rw [insert_erase hv, ite_eq_left hvi.symm] at h4
      rw [h3, h4, hvi]
    have h5 : 0 < #(fibre s S i) := by
      obtain ⟨u, hu, hui⟩ := mem_image.mp (max'_mem _ (hS.image s))
      exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hui⟩⟩
    refine Nat.eq_of_mul_eq_mul_left h5 ?_
    rw [mul_sum, sum_congr rfl h2, sum_const, smul_eq_mul]
    rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
