module

public import ONModel3D.Definition
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.SuccPred
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FinCases

/-! The maximum of a function on a cube is bounded by the squares of its mixed differences of
order at most one in each direction, plateau/maximum.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open Finset

variable {r : ℕ}

/-- The segment of the coordinates of a box. -/
def segment (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) r

/-- The weight of a direction without and with a difference. -/
def cost (r : ℕ) (b : Bool) : ℝ := if b then 2 * (2 * r + 1) else 2 / (2 * r + 1)

theorem cost_nonneg (r : ℕ) (b : Bool) : 0 ≤ cost r b := by
  cases b <;> simp only [cost] <;> simp <;> positivity

theorem segment_card (r : ℕ) : ((segment r).card : ℝ) = 2 * r + 1 := by
  have h : (segment r).card = 2 * r + 1 := by
    rw [segment, Int.card_Icc]
    omega
  rw [h]
  push_cast
  ring

theorem path_le (w : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    |w b - w a| ≤ ∑ z ∈ Ico a b, |w (z + 1) - w z| := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction n with
  | zero => simp
  | succ n ih =>
    have h : a ≤ a + n := by omega
    rw [Nat.cast_succ, ← add_assoc, ← insert_Ico_right_eq_Ico_add_one h, sum_insert (by simp)]
    exact (abs_sub_le _ (w (a + n)) _).trans (add_le_add le_rfl ih)

/-- One direction. -/
theorem line_le (w : ℤ → ℝ) {x : ℤ} (hx : x ∈ segment r) : w x ^ 2 ≤
    cost r false * ∑ y ∈ segment r, w y ^ 2 + cost r true * ∑ y ∈ segment r, (w (y + 1) - w y) ^ 2 := by
  have hn : (0:ℝ) < 2 * r + 1 := by positivity
  set V := ∑ z ∈ segment r, |w (z + 1) - w z| with hV
  have hstep {a b : ℤ} (ha : a ∈ segment r) (hb : b ∈ segment r) (hab : a ≤ b) : |w b - w a| ≤ V := by
    refine (path_le w hab).trans (sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => abs_nonneg _)
    have h1 := mem_Icc.mp ha
    have h2 := mem_Icc.mp hb
    have h3 := mem_Ico.mp hz
    exact mem_Icc.mpr (by omega)
  have hpair (y : ℤ) (hy : y ∈ segment r) : |w x| ≤ |w y| + V := by
    have h1 : |w x - w y| ≤ V := by
      rcases le_total y x with h | h
      · exact hstep hy hx h
      · rw [abs_sub_comm]
        exact hstep hx hy h
    have h2 := abs_sub_abs_le_abs_sub (w x) (w y)
    linarith
  have h1 : (2 * r + 1) * |w x| ≤ ∑ y ∈ segment r, |w y| + (2 * r + 1) * V := by
    have := sum_le_sum hpair
    rwa [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, segment_card] at this
  have h2 := sq_sum_le_card_mul_sum_sq (s := segment r) (f := fun y => |w y|)
  have h3 := sq_sum_le_card_mul_sum_sq (s := segment r) (f := fun y => |w (y + 1) - w y|)
  simp only [sq_abs, segment_card] at h2 h3
  rw [← hV] at h3
  set X := ∑ y ∈ segment r, |w y|
  set P := ∑ y ∈ segment r, w y ^ 2
  set Q := ∑ y ∈ segment r, (w (y + 1) - w y) ^ 2
  have h4 : |w x| ≤ X / (2 * r + 1) + V := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hn]
    linarith
  have h5 : (X / (2 * r + 1)) ^ 2 ≤ P / (2 * r + 1) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn]
    nlinarith
  have h6 := pow_le_pow_left₀ (abs_nonneg (w x)) h4 2
  rw [sq_abs] at h6
  calc w x ^ 2 ≤ 2 * (X / (2 * r + 1)) ^ 2 + 2 * V ^ 2 := by
        nlinarith [sq_nonneg (X / (2 * r + 1) - V)]
    _ ≤ 2 * (P / (2 * r + 1)) + 2 * ((2 * r + 1) * Q) := by linarith
    _ = _ := by
      simp only [cost]
      simp
      ring

/-- A function or its difference in one direction. -/
def diff (i : Fin 3) (b : Bool) (v : Site → ℝ) : Site → ℝ :=
  if b then fun y => v (y + Pi.single i 1) - v y else v

/-- The sum over a box in coordinates. -/
theorem box_split (r : ℕ) (f : Site → ℝ) :
    ∑ y ∈ box r, f y = ∑ a ∈ segment r, ∑ b ∈ segment r, ∑ c ∈ segment r, f ![a, b, c] := by
  simp only [← sum_product']
  refine (sum_nbij' (fun p : ℤ × ℤ × ℤ => ![p.1, p.2.1, p.2.2]) (fun y => (y 0, y 1, y 2)) ?_ ?_ ?_ ?_
    ?_).symm
  · rintro ⟨a, b, c⟩ h
    simp only [mem_product] at h
    refine Fintype.mem_piFinset.mpr fun k => ?_
    fin_cases k
    exacts [h.1, h.2.1, h.2.2]
  · intro y hy
    have h := Fintype.mem_piFinset.mp hy
    simp only [mem_product]
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨a, b, c⟩ _
    rfl
  · intro y _
    funext k
    fin_cases k <;> rfl
  · intro p _
    rfl

/-- The three directions. -/
theorem cube_le (v : Site → ℝ) {x : Site} (hx : x ∈ box r) : v x ^ 2 ≤
    ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, cost r a * cost r b * cost r c *
      ∑ y ∈ box r, diff 2 c (diff 1 b (diff 0 a v)) y ^ 2 := by
  have h := Fintype.mem_piFinset.mp hx
  have hx' : x = ![x 0, x 1, x 2] := by
    funext k
    fin_cases k <;> rfl
  have g0 (v : Site → ℝ) (b c : ℤ) : v ![x 0, b, c] ^ 2 ≤
      ∑ s : Bool, cost r s * ∑ a ∈ segment r, diff 0 s v ![a, b, c] ^ 2 := by
    have h1 := line_le (fun a => v ![a, b, c]) (h 0)
    have e (a : ℤ) : (![a + 1, b, c] : Site) = ![a, b, c] + Pi.single 0 1 := by
      funext k
      fin_cases k <;> simp
    simp only [e] at h1
    rw [Fintype.sum_bool, add_comm]
    exact h1
  have g1 (v : Site → ℝ) (a c : ℤ) : v ![a, x 1, c] ^ 2 ≤
      ∑ s : Bool, cost r s * ∑ b ∈ segment r, diff 1 s v ![a, b, c] ^ 2 := by
    have h1 := line_le (fun b => v ![a, b, c]) (h 1)
    have e (b : ℤ) : (![a, b + 1, c] : Site) = ![a, b, c] + Pi.single 1 1 := by
      funext k
      fin_cases k <;> simp
    simp only [e] at h1
    rw [Fintype.sum_bool, add_comm]
    exact h1
  have g2 (v : Site → ℝ) (a b : ℤ) : v ![a, b, x 2] ^ 2 ≤
      ∑ s : Bool, cost r s * ∑ c ∈ segment r, diff 2 s v ![a, b, c] ^ 2 := by
    have h1 := line_le (fun c => v ![a, b, c]) (h 2)
    have e (c : ℤ) : (![a, b, c + 1] : Site) = ![a, b, c] + Pi.single 2 1 := by
      funext k
      fin_cases k <;> simp
    simp only [e] at h1
    rw [Fintype.sum_bool, add_comm]
    exact h1
  rw [hx']
  refine (g0 v _ _).trans (sum_le_sum fun s _ => ?_)
  calc _ ≤ cost r s * ∑ a ∈ segment r, ∑ t : Bool, cost r t * ∑ b ∈ segment r,
        ∑ u : Bool, cost r u * ∑ c ∈ segment r, diff 2 u (diff 1 t (diff 0 s v)) ![a, b, c] ^ 2 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => (g1 _ a _).trans
          (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => g2 _ a b)
            (cost_nonneg r t))) (cost_nonneg r s)
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum, ← mul_assoc]
      simp only [sum_comm (s := segment r) (t := (univ : Finset Bool)), mul_sum, box_split]
      refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun c _ => ?_
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
