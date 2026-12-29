module

public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Counting grid cells along the boundary of a rectangle

The signed distance to a rectangle in the maximum norm is at most m in
absolute value only on four strips. A grid of mesh s covers them with a
number of cells which is linear in the longest side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square

open Finset

variable {x y l t s m a b z : ℝ}

/-- Signed distance to the rectangle with corner `(x,y)` and sides `l,t`. -/
def level (x y l t : ℝ) (z : ℂ) : ℝ :=
  max (max (x - z.re) (z.re - (x + l))) (max (y - z.im) (z.im - (y + t)))

def span (s a b : ℝ) : Finset ℤ := Finset.Icc ⌊a / s⌋ ⌊b / s⌋

theorem mem_span (hs : 0 < s) (ha : a ≤ z) (hb : z ≤ b) : ⌊z / s⌋ ∈ span s a b :=
  Finset.mem_Icc.mpr ⟨Int.floor_le_floor (div_le_div_of_nonneg_right ha hs.le),
    Int.floor_le_floor (div_le_div_of_nonneg_right hb hs.le)⟩

theorem card_span (hs : 0 < s) (hab : a ≤ b) : ((span s a b).card : ℝ) ≤ (b - a) / s + 2 := by
  have h : ⌊a / s⌋ ≤ ⌊b / s⌋ := Int.floor_le_floor (div_le_div_of_nonneg_right hab hs.le)
  have hc : ((span s a b).card : ℤ) = ⌊b / s⌋ + 1 - ⌊a / s⌋ := by
    rw [span, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have hr : ((span s a b).card : ℝ) = ⌊b / s⌋ + 1 - ⌊a / s⌋ := by exact_mod_cast hc
  rw [hr, sub_div]
  linarith [Int.floor_le (b / s), Int.lt_floor_add_one (a / s)]

/-- Cells which can meet the points at signed distance at most m. -/
def cells (x y l t s m : ℝ) : Finset (ℤ × ℤ) :=
  (span s (x - m) (x + m) ∪ span s (x + l - m) (x + l + m)) ×ˢ span s (y - m) (y + t + m) ∪
    span s (x - m) (x + l + m) ×ˢ (span s (y - m) (y + m) ∪ span s (y + t - m) (y + t + m))

def cell (s : ℝ) (z : ℂ) : ℤ × ℤ := (⌊z.re / s⌋, ⌊z.im / s⌋)

theorem mem_cells (hs : 0 < s) {z : ℂ} (hz : |level x y l t z| ≤ m) :
    cell s z ∈ cells x y l t s m := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz
  obtain ⟨h₃, h₄⟩ := max_le_iff.mp h₂
  obtain ⟨ha, hb⟩ := max_le_iff.mp h₃
  obtain ⟨hc, hd⟩ := max_le_iff.mp h₄
  have hx : ⌊z.re / s⌋ ∈ span s (x - m) (x + l + m) := mem_span hs (by linarith) (by linarith)
  have hy : ⌊z.im / s⌋ ∈ span s (y - m) (y + t + m) := mem_span hs (by linarith) (by linarith)
  simp only [cells, cell, mem_union, mem_product]
  rcases le_max_iff.mp h₁ with h | h <;> rcases le_max_iff.mp h with h | h
  · exact Or.inl ⟨Or.inl (mem_span hs (by linarith) (by linarith)), hy⟩
  · exact Or.inl ⟨Or.inr (mem_span hs (by linarith) (by linarith)), hy⟩
  · exact Or.inr ⟨hx, Or.inl (mem_span hs (by linarith) (by linarith))⟩
  · exact Or.inr ⟨hx, Or.inr (mem_span hs (by linarith) (by linarith))⟩

theorem card_cells (hs : 0 < s) (hl : 0 ≤ l) (ht : 0 ≤ t) (hm : 0 ≤ m) :
    ((cells x y l t s m).card : ℝ) ≤ 2 * (2 * m / s + 2) * ((l + t + 4 * m) / s + 4) := by
  have h₁ := card_span (s := s) (a := x - m) (b := x + m) hs (by linarith)
  have h₂ := card_span (s := s) (a := x + l - m) (b := x + l + m) hs (by linarith)
  have h₃ := card_span (s := s) (a := y - m) (b := y + m) hs (by linarith)
  have h₄ := card_span (s := s) (a := y + t - m) (b := y + t + m) hs (by linarith)
  have h₅ := card_span (s := s) (a := x - m) (b := x + l + m) hs (by linarith)
  have h₆ := card_span (s := s) (a := y - m) (b := y + t + m) hs (by linarith)
  rw [show x + m - (x - m) = 2 * m by ring] at h₁
  rw [show x + l + m - (x + l - m) = 2 * m by ring] at h₂
  rw [show y + m - (y - m) = 2 * m by ring] at h₃
  rw [show y + t + m - (y + t - m) = 2 * m by ring] at h₄
  rw [show x + l + m - (x - m) = l + 2 * m by ring] at h₅
  rw [show y + t + m - (y - m) = t + 2 * m by ring] at h₆
  have hu : ((cells x y l t s m).card : ℝ) ≤
      ((span s (x - m) (x + m)).card + (span s (x + l - m) (x + l + m)).card) *
          (span s (y - m) (y + t + m)).card +
        (span s (x - m) (x + l + m)).card *
          ((span s (y - m) (y + m)).card + (span s (y + t - m) (y + t + m)).card) := by
    have h := (card_union_le _ _ : (cells x y l t s m).card ≤ _)
    rw [card_product, card_product] at h
    exact_mod_cast h.trans (add_le_add (Nat.mul_le_mul_right _ (card_union_le _ _))
      (Nat.mul_le_mul_left _ (card_union_le _ _)))
  have hp : 0 ≤ 2 * m / s + 2 := by positivity
  have hq : 0 ≤ (l + 2 * m) / s + 2 := by positivity
  refine hu.trans ((add_le_add (mul_le_mul (add_le_add h₁ h₂) h₆ (by positivity) (by positivity))
    (mul_le_mul h₅ (add_le_add h₃ h₄) (by positivity) hq)).trans_eq ?_)
  field_simp
  ring

theorem near_of_cell (hs : 0 < s) {z w : ℂ} (h : cell s z = cell s w) : ‖z - w‖ ≤ 2 * s := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hr := (Int.abs_sub_lt_one_of_floor_eq_floor h₁).le
  have hi := (Int.abs_sub_lt_one_of_floor_eq_floor h₂).le
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_one hs] at hr hi
  refine (Complex.norm_le_abs_re_add_abs_im (z - w)).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  linarith

theorem level_sub_le (x y l t : ℝ) (z w : ℂ) : level x y l t z - level x y l t w ≤ ‖z - w‖ := by
  have hr := (Complex.abs_re_le_norm (z - w))
  have hi := (Complex.abs_im_le_norm (z - w))
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  obtain ⟨h₁, h₂⟩ := abs_le.mp hr
  obtain ⟨h₃, h₄⟩ := abs_le.mp hi
  have ha : x - w.re ≤ level x y l t w := (le_max_left _ _).trans (le_max_left _ _)
  have hb : w.re - (x + l) ≤ level x y l t w := (le_max_right _ _).trans (le_max_left _ _)
  have hc : y - w.im ≤ level x y l t w := (le_max_left _ _).trans (le_max_right _ _)
  have hd : w.im - (y + t) ≤ level x y l t w := (le_max_right _ _).trans (le_max_right _ _)
  rw [sub_le_iff_le_add]
  exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))

theorem level_lipschitz (x y l t : ℝ) (z w : ℂ) :
    |level x y l t z - level x y l t w| ≤ ‖z - w‖ :=
  abs_le.mpr ⟨by linarith [level_sub_le x y l t w z, norm_sub_rev z w], level_sub_le _ _ _ _ _ _⟩

/-- The signed distance to an enlarged rectangle. -/
theorem level_grow (x y l t e : ℝ) (z : ℂ) :
    level (x - e) (y - e) (l + 2 * e) (t + 2 * e) z = level x y l t z - e := by
  simp only [level, ← max_sub_sub_right]
  congr 2 <;> ring

/-- The depth of a point is at most half of either side. -/
theorem depth_le (x y l t : ℝ) (z : ℂ) : -(max l t) ≤ 2 * level x y l t z := by
  have ha : x - z.re ≤ level x y l t z := (le_max_left _ _).trans (le_max_left _ _)
  have hb : z.re - (x + l) ≤ level x y l t z := (le_max_right _ _).trans (le_max_left _ _)
  linarith [le_max_left l t]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Square
end
