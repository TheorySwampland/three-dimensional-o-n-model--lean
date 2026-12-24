module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Section
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The graph of the layers between two planes of a periodic prism. Time edges
join consecutive layers and lateral edges stay in a layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

variable {n M : ℕ} {β : ℝ}


/-- The following layer, or the same layer at the end. -/
def next (r : Fin n) : Fin n := if h : r.val + 1 < n then ⟨r.val + 1, h⟩ else r

/-- The second endpoint of an edge. -/
def head (e : Layers n M × Fin 3) : Layers n M :=
  if e.2 = 0 then (next e.1.1, e.1.2) else (e.1.1, e.1.2 + lateral e.2)

/-- The coupling, which vanishes for the time edges of the last layer. -/
def bond (β : ℝ) (e : Layers n M × Fin 3) : ℝ :=
  if e.2 = 0 then if e.1.1.val + 1 < n then β else 0 else β

/-- The number of steps from the first plane. -/
def height (x : Layers n M) : ℕ := x.1.val + 1

theorem next_val {r : Fin n} (h : r.val + 1 < n) : (next r).val = r.val + 1 := by
  rw [next, dite_eq_left h]

theorem next_last {r : Fin n} (h : ¬r.val + 1 < n) : next r = r := by
  rw [next, dite_eq_right h]

theorem height_head (e : Layers n M × Fin 3) :
    height (head e) = if e.2 = 0 ∧ e.1.1.val + 1 < n then height e.1 + 1 else height e.1 := by
  by_cases h0 : e.2 = 0
  · by_cases h1 : e.1.1.val + 1 < n
    · simp only [head, h0, h1, height, next_val h1, ite_true, and_self]
    · simp only [head, h0, h1, height, next_last h1, ite_true, ite_false, and_false]
  · simp only [head, h0, height, ite_false, false_and]

variable [NeZero M]

theorem card_height (r : ℕ) :
    ((Finset.univ.filter fun x : Layers n M => height x = r).card : ℝ) ≤ (M:ℝ)^2 := by
  have h : (Finset.univ.filter fun x : Layers n M => height x = r).card ≤
      (Finset.univ : Finset (Plate M)).card := by
    refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
    intro x hx y hy hxy
    have h1 : height x = r := (Finset.mem_filter.mp hx).2
    have h2 : height y = r := (Finset.mem_filter.mp hy).2
    simp only [height] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) hxy
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card] at h
  rw [sq]
  exact_mod_cast h

/-- The layers between two planes form a layered graph. -/
theorem layered (hβ : 0 ≤ β) :
    Layered (Prod.fst : Layers n M × Fin 3 → Layers n M) head (bond β) height n β ((M:ℝ)^2) where
  coupling e := by
    unfold bond
    split_ifs
    exacts [hβ, le_rfl, hβ]
  strength := hβ
  area := sq_nonneg _
  range x := ⟨Nat.succ_pos _, x.1.isLt⟩
  step e := by
    rw [height_head]
    split_ifs <;> omega
  degree G hG := by
    have h1 (e : Layers n M × Fin 3) : (if height e.1 = height (head e) then 0 else
        bond β e * (G e.1 + G (head e))) = if e.2 = 0 then
          (if e.1.1.val + 1 < n then β * (G e.1 + G (next e.1.1, e.1.2)) else 0) else 0 := by
      rw [height_head]
      by_cases h0 : e.2 = 0
      · by_cases h1 : e.1.1.val + 1 < n
        · simp [h0, h1, bond, head]
        · simp [h1]
      · simp [h0]
    simp only [h1]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ x : Layers n M, (if x.1.val + 1 < n then G (next x.1, x.2) else 0) ≤ ∑ x, G x := by
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun x : Layers n M => (next x.1, x.2))
          (Finset.univ.filter fun x : Layers n M => x.1.val + 1 < n) := by
        intro x hx y hy hxy
        have h3 := next_val (Finset.mem_filter.mp hx).2
        have h4 := next_val (Finset.mem_filter.mp hy).2
        obtain ⟨h5, h6⟩ := Prod.ext_iff.mp hxy
        have h7 := congrArg Fin.val h5
        dsimp only at h7
        exact Prod.ext (Fin.ext (by omega)) h6
      rw [← Finset.sum_image (g := fun x : Layers n M => (next x.1, x.2)) (f := G) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hG x
    have h3 : ∑ x : Layers n M, (if x.1.val + 1 < n then β * (G x + G (next x.1, x.2)) else 0) ≤
        ∑ x, (β * G x + β * (if x.1.val + 1 < n then G (next x.1, x.2) else 0)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs
      · exact le_of_eq (mul_add _ _ _)
      · rw [mul_zero, add_zero]
        exact mul_nonneg hβ (hG x)
    refine h3.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := mul_le_mul_of_nonneg_left h2 hβ
    linarith only [h4]
  crossing r := by
    have h1 (e : Layers n M × Fin 3) : (if height e.1 = height (head e) then 0 else
        if min (height e.1) (height (head e)) = r then bond β e else 0) ≤
          if e.2 = 0 then (if height e.1 = r then β else 0) else 0 := by
      rw [height_head]
      by_cases h0 : e.2 = 0
      · by_cases h1 : e.1.1.val + 1 < n
        · simp [h0, h1, bond]
        · simp only [h0, h1, and_false, ite_false, ite_true]
          split_ifs
          exacts [hβ, le_rfl]
      · simp [h0]
    refine (Finset.sum_le_sum fun e _ => h1 e).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (card_height r) hβ
  size := card_height

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
