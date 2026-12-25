module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Line
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! Sums of the inverse distance over the sites of a tube of width `p` and length `2 ^ n * p`,
non-gaussianity/plateau/tube.md, (4), and over its dyadic shells. The centre is any site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset

/-- The largest difference of the coordinates. -/
def gap (x y : Fin 3 → ℤ) : ℕ := max (y 0 - x 0).natAbs (max (y 1 - x 1).natAbs (y 2 - x 2).natAbs)

theorem gap_comm (x y : Fin 3 → ℤ) : gap x y = gap y x := by simp only [gap]; omega

theorem gap_eq_zero {x y : Fin 3 → ℤ} : gap x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext k
    simp only [gap] at h
    fin_cases k <;> simp <;> omega
  · rintro rfl
    simp [gap]

/-- Two short sides. -/
structure IsTube (s : Fin 3 → Finset ℤ) (p n : ℕ) : Prop where
  pos : 1 ≤ p
  first : (s 0).card ≤ p
  second : (s 1).card ≤ p
  third : (s 2).card ≤ 2 ^ n * p

variable {s : Fin 3 → Finset ℤ} {p n : ℕ}

theorem product_le (s : Fin 3 → Finset ℤ) {f : (Fin 3 → ℤ) → ℝ} {g : Fin 3 → ℤ → ℝ} {c : Fin 3 → ℝ}
    (hg : ∀ k t, 0 ≤ g k t) (hf : ∀ y, f y ≤ g 0 (y 0) * g 1 (y 1) * g 2 (y 2))
    (hc : ∀ k, ∑ t ∈ s k, g k t ≤ c k) :
    ∑ y ∈ Fintype.piFinset s, f y ≤ c 0 * c 1 * c 2 := by
  have h1 : ∑ y ∈ Fintype.piFinset s, g 0 (y 0) * g 1 (y 1) * g 2 (y 2) = ∏ k, ∑ t ∈ s k, g k t := by
    rw [prod_univ_sum]
    exact sum_congr rfl fun y _ => by rw [Fin.prod_univ_three]
  refine (sum_le_sum fun y _ => hf y).trans (h1.trans_le ?_)
  rw [Fin.prod_univ_three]
  have h0 (k : Fin 3) : 0 ≤ ∑ t ∈ s k, g k t := sum_nonneg fun t _ => hg k t
  exact mul_le_mul (mul_le_mul (hc 0) (hc 1) (h0 1) ((h0 0).trans (hc 0))) (hc 2) (h0 2)
    (mul_nonneg ((h0 0).trans (hc 0)) ((h0 1).trans (hc 1)))

/-- One shell. -/
theorem shell_le (h : IsTube s p n) (x : Fin 3 → ℤ) {P : ℕ} (hP : 1 ≤ P) :
    ∑ y ∈ Fintype.piFinset s, (if P ≤ gap x y ∧ gap x y < 2 * P then ((gap x y : ℕ) : ℝ)⁻¹ else 0) ≤
      4 * (p : ℝ) ^ 2 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 := product_le s (f := fun y => if P ≤ gap x y ∧ gap x y < 2 * P then
      ((gap x y : ℕ) : ℝ)⁻¹ else 0)
    (g := ![fun _ => 1, fun _ => 1, fun t => (P : ℝ)⁻¹ * if (t - x 2).natAbs < 2 * P then 1 else 0])
    (c := ![p, p, 4]) (fun k t => by fin_cases k <;> simp; positivity) (fun y => ?_) (fun k => ?_)
  · refine h1.trans_eq ?_
    simp
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    split_ifs with h1 h2 h2
    · rw [mul_one]
      exact inv_anti₀ hP' (by exact_mod_cast h1.1)
    · simp only [gap] at h1
      omega
    · positivity
    · simp
  · fin_cases k
    · simpa using h.first
    · simpa using h.second
    · have h2 := mul_le_mul_of_nonneg_left (close_count (s 2) (x 2) (2 * P)) (inv_nonneg.mpr hP'.le)
      simp only [Fin.reduceFinMk, Matrix.cons_val, ← mul_sum]
      refine h2.trans_eq ?_
      push_cast
      field_simp
      norm_num

/-- The square of the inverse distance outside a ball, in the units of its radius. -/
theorem tail_le (h : IsTube s p n) (x : Fin 3 → ℤ) {P : ℕ} (hP : 1 ≤ P) :
    ∑ y ∈ Fintype.piFinset s, (if P ≤ gap x y then (P : ℝ) * (((gap x y : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
      6 * (p : ℝ) ^ 2 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 := product_le s (f := fun y => if P ≤ gap x y then
      (P : ℝ) * (((gap x y : ℕ) : ℝ) ^ 2)⁻¹ else 0)
    (g := ![fun _ => 1, fun _ => 1, fun t => if (t - x 2).natAbs < P then (P : ℝ)⁻¹ else
      P * (((t - x 2).natAbs : ℝ) ^ 2)⁻¹])
    (c := ![p, p, 6]) (fun k t => by fin_cases k <;> simp; split_ifs <;> positivity)
    (fun y => ?_) (fun k => ?_)
  · refine h1.trans_eq ?_
    simp
    ring
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul]
    by_cases h1 : P ≤ gap x y
    · rw [ite_eq_left h1]
      have h1' : (P : ℝ) ≤ (gap x y : ℕ) := by exact_mod_cast h1
      split_ifs with h2
      · calc (P : ℝ) * (((gap x y : ℕ) : ℝ) ^ 2)⁻¹ ≤ P * ((P : ℝ) ^ 2)⁻¹ := by gcongr
          _ = _ := by field_simp
      · have h3 : (y 2 - x 2).natAbs ≤ gap x y := by simp only [gap]; omega
        have h4 : (0 : ℝ) < (y 2 - x 2).natAbs := by
          exact_mod_cast (lt_of_lt_of_le hP (not_lt.mp h2))
        have h5 : ((y 2 - x 2).natAbs : ℝ) ≤ (gap x y : ℕ) := by exact_mod_cast h3
        gcongr
    · rw [ite_eq_right h1]
      split_ifs <;> positivity
  · fin_cases k
    · simpa using h.first
    · simpa using h.second
    · exact far_sum (s 2) (x 2) hP

/-- The inverse distance in a ball. -/
theorem ball_le (s : Fin 3 → Finset ℤ) (x : Fin 3 → ℤ) (P : ℕ) :
    ∑ y ∈ Fintype.piFinset s, (if gap x y < P then ((gap x y : ℕ) : ℝ)⁻¹ else 0) ≤
      72 * (P : ℝ) ^ 2 := by
  have h1 := product_le s (f := fun y => if gap x y < P then ((gap x y : ℕ) : ℝ)⁻¹ else 0)
    (g := ![fun t => if (t - x 0).natAbs < P then root (t - x 0).natAbs else 0,
      fun t => if (t - x 1).natAbs < P then root (t - x 1).natAbs else 0,
      fun t => if (t - x 2).natAbs < P then 1 else 0])
    (c := ![6 * √P, 6 * √P, 2 * P])
    (fun k t => by fin_cases k <;> simp <;> split_ifs <;> simp [root_nonneg])
    (fun y => ?_) (fun k => ?_)
  · refine h1.trans_eq ?_
    have := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) P)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 72 * (P : ℝ) * this
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases h1 : gap x y < P
    · have h2 := h1
      simp only [gap, max_lt_iff] at h2
      rw [ite_eq_left h1, ite_eq_left h2.1, ite_eq_left h2.2.1, ite_eq_left h2.2.2, mul_one]
      rcases Nat.eq_zero_or_pos (gap x y) with h0 | h0
      · rw [h0, Nat.cast_zero, inv_zero]
        exact mul_nonneg (root_nonneg _) (root_nonneg _)
      · rw [root, root, ← mul_inv]
        have h0' : (0 : ℝ) < (gap x y : ℕ) := by exact_mod_cast h0
        have ha : (max (y 0 - x 0).natAbs 1 : ℕ) ≤ gap x y := by simp only [gap] at h0 ⊢; omega
        have hb : (max (y 1 - x 1).natAbs 1 : ℕ) ≤ gap x y := by simp only [gap] at h0 ⊢; omega
        have hs (a : ℕ) (h : 1 ≤ a) : 0 < √(a : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h)
        refine inv_anti₀ (mul_pos (hs _ (le_max_right _ _)) (hs _ (le_max_right _ _))) ?_
        refine (mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr ha))
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr hb)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
        exact Real.mul_self_sqrt h0'.le
    · rw [ite_eq_right h1]
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;> simp [root_nonneg]
  · fin_cases k
    · exact close_root (s 0) (x 0) P
    · exact close_root (s 1) (x 1) P
    · exact close_count (s 2) (x 2) P

theorem cover (P n m : ℕ) (hm : P ≤ m) :
    (∃ j < n, 2 ^ j * P ≤ m ∧ m < 2 * (2 ^ j * P)) ∨ 2 ^ n * P ≤ m := by
  induction n with
  | zero => right; simpa using hm
  | succ n ih =>
    rcases ih with ⟨j, hj, h⟩ | h
    · exact .inl ⟨j, by omega, h⟩
    · by_cases h' : m < 2 * (2 ^ n * P)
      · exact .inl ⟨n, by omega, h, h'⟩
      · right
        rw [pow_succ]
        linarith [not_lt.mp h']

/-- The inverse distance over a whole tube, plateau/tube.md, (4). -/
theorem tube_le (h : IsTube s p n) (x : Fin 3 → ℤ) :
    ∑ y ∈ Fintype.piFinset s, ((gap x y : ℕ) : ℝ)⁻¹ ≤ 300 * (n + 1) * (p : ℝ) ^ 2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast h.pos
  have hj (j : ℕ) : 1 ≤ 2 ^ j * p := Nat.mul_pos (by positivity) h.pos
  have h1 : ∀ y ∈ Fintype.piFinset s, ((gap x y : ℕ) : ℝ)⁻¹ ≤
      (if gap x y < p then ((gap x y : ℕ) : ℝ)⁻¹ else 0) +
        ∑ j ∈ range n, (if 2 ^ j * p ≤ gap x y ∧ gap x y < 2 * (2 ^ j * p) then
          ((gap x y : ℕ) : ℝ)⁻¹ else 0) + ((2 ^ n * p : ℕ) : ℝ)⁻¹ := fun y _ => by
    have h0 : (0 : ℝ) ≤ ((gap x y : ℕ) : ℝ)⁻¹ := by positivity
    have hs : (0 : ℝ) ≤ ∑ j ∈ range n, (if 2 ^ j * p ≤ gap x y ∧ gap x y < 2 * (2 ^ j * p) then
        ((gap x y : ℕ) : ℝ)⁻¹ else 0) := sum_nonneg fun j _ => ite_nonneg h0 le_rfl
    have hl : (0 : ℝ) ≤ ((2 ^ n * p : ℕ) : ℝ)⁻¹ := by positivity
    by_cases hg : gap x y < p
    · rw [ite_eq_left hg]
      linarith
    · rw [ite_eq_right hg, zero_add]
      rcases cover p n _ (not_lt.mp hg) with ⟨j, hj, hc⟩ | hc
      · have h2 := single_le_sum (f := fun j => if 2 ^ j * p ≤ gap x y ∧ gap x y < 2 * (2 ^ j * p) then
          ((gap x y : ℕ) : ℝ)⁻¹ else 0) (fun j _ => ite_nonneg h0 le_rfl) (mem_range.mpr hj)
        simp only [ite_eq_left hc] at h2
        linarith
      · have h2 : ((gap x y : ℕ) : ℝ)⁻¹ ≤ ((2 ^ n * p : ℕ) : ℝ)⁻¹ :=
          inv_anti₀ (by exact_mod_cast hj n) (by exact_mod_cast hc)
        linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul, Fintype.card_piFinset,
    Fin.prod_univ_three]
  have h2 := ball_le s x p
  have h3 : ∑ j ∈ range n, ∑ y ∈ Fintype.piFinset s, (if 2 ^ j * p ≤ gap x y ∧
      gap x y < 2 * (2 ^ j * p) then ((gap x y : ℕ) : ℝ)⁻¹ else 0) ≤ n * (4 * (p : ℝ) ^ 2) := by
    refine (sum_le_sum fun j _ => shell_le h x (hj j)).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have h4 : (((s 0).card * (s 1).card * (s 2).card : ℕ) : ℝ) * ((2 ^ n * p : ℕ) : ℝ)⁻¹ ≤ (p : ℝ) ^ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast hj n)]
    have := Nat.mul_le_mul (Nat.mul_le_mul h.first h.second) h.third
    calc (((s 0).card * (s 1).card * (s 2).card : ℕ) : ℝ) ≤ ((p * p * (2 ^ n * p) : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = _ := by push_cast; ring
  have h5 : (0 : ℝ) ≤ n * (p : ℝ) ^ 2 := by positivity
  nlinarith [sq_nonneg (p : ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
