module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Level
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

/-! Integer observations immediately before two real first crossings.
Both use the same real interval and table. Each rounding costs less than
one unit in the depth and separation estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window

open Set

/-- Read two radii before the first visit, rounding down only at the end. -/
def rewind (L x : ℝ) : ℕ := ⌊x - 2 * L⌋₊

variable {M : ℝ → ℝ} {l r x q δ e L : ℝ}

/-- At a first arrival every point of the previous four radii is above
the target. The one-sided slope bound gives the matching upper bound. -/
theorem First.previous (h : First M l r q x) (hs : Slope M l r e)
    (he : 0 ≤ e) (hx : 4 * L ≤ x - l) {u : ℝ} (hu : u ∈ Icc (x - 4 * L) x) :
    q ≤ M u ∧ M u ≤ q + 4 * (e * L) := by
  have hlu : l ≤ u := by linarith only [hu.1, hx]
  have hle := hs.loss ⟨hlu, hu.2.trans h.mem.2⟩ h.mem hu.2
  have hmul := mul_le_mul_of_nonneg_left (show x - u ≤ 4 * L by linarith only [hu.1]) he
  exact ⟨h.le ⟨hlu, hu.2⟩, by linarith only [hle, h.hit, hmul]⟩

/-- The whole real window centered at the sampled integer lies in the
controlled part of the past, including the rounding error. -/
theorem First.window (h : First M l r q x) (hs : Slope M l r e) (hl : 0 ≤ l)
    (he : 0 ≤ e) (hL : 1 ≤ L) (hx : 4 * L ≤ x - l) :
    (rewind L x : ℝ) ≤ x - 2 * L ∧ x - 2 * L < (rewind L x : ℝ) + 1 ∧
      ∀ u : ℝ, |u - (rewind L x : ℝ)| ≤ L → |M u - q| ≤ 4 * (e * L) := by
  have hle : (rewind L x : ℝ) ≤ x - 2 * L :=
    Nat.floor_le (by linarith only [hl, hx, hL])
  have hlt : x - 2 * L < (rewind L x : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hle, hlt, fun u hu => ?_⟩
  obtain ⟨hu₁, hu₂⟩ := abs_le.mp hu
  obtain ⟨hlo, hhi⟩ := h.previous hs he hx (u := u)
    ⟨by linarith only [hu₁, hlt, hL], by linarith only [hu₂, hle, hL]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith only [hhi]

/-- The integer readings at the upper and lower levels retain explicit
distances to both ends of the trimmed segment and to each other. -/
structure Reading (M : ℝ → ℝ) (l r q δ e L : ℝ) (p t : ℕ) : Prop where
  high : ∃ x, First M l r (q + δ) x ∧ p = rewind L x
  low : ∃ y, First M l r (q - δ) y ∧ t = rewind L y
  room : 6 * L < δ / e
  left : δ / e - 4 * L - 1 < (p : ℝ) - (l + 2 * L)
  right : δ / e ≤ (r - 2 * L) - (t : ℝ)
  gap : 2 * (δ / e) - 1 < (t : ℝ) - p
  upper : ∀ u : ℝ, |u - (p : ℝ)| ≤ L → |M u - (q + δ)| ≤ 4 * (e * L)
  lower : ∀ u : ℝ, |u - (t : ℝ)| ≤ L → |M u - (q - δ)| ≤ 4 * (e * L)

/-- Two first crossings in one downward passage. A positive loss rate
follows from the drop itself, so division by e is justified locally. -/
theorem Slope.read (h : Slope M l r e) (hl : 0 ≤ l) (hlr : l ≤ r)
    (hhi : q + 2 * δ ≤ M l) (hlo : M r ≤ q - 2 * δ)
    (hδ : 0 < δ) (hL : 1 ≤ L) (hsmall : 6 * (e * L) < δ) :
    ∃ p t : ℕ, Reading M l r q δ e L p t := by
  have he : 0 < e := pos_of_mul_pos_left
    (lt_of_lt_of_le (by linarith only [hhi, hlo, hδ])
      (h.loss (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hlr)) (sub_nonneg.mpr hlr)
  have hroom : 6 * L < δ / e := (lt_div_iff₀' he).mpr (by linarith only [hsmall])
  obtain ⟨x, hx⟩ := first (q := q + δ) h.cont hlr
    (by linarith only [hhi, hδ]) (by linarith only [hlo, hδ])
  obtain ⟨y, hy⟩ := first (q := q - δ) h.cont hlr
    (by linarith only [hhi, hδ]) (by linarith only [hlo, hδ])
  have hxy : x < y := by
    by_contra! hle
    linarith only [hx.le ⟨hy.mem.1, hle⟩, hy.hit, hδ]
  have ha : δ / e ≤ x - l := by
    apply (div_le_iff₀' he).mpr
    linarith only [hhi, hx.hit, h.loss (left_mem_Icc.mpr hlr) hx.mem hx.mem.1]
  have hb : δ / e ≤ r - y := by
    apply (div_le_iff₀' he).mpr
    linarith only [hlo, hy.hit, h.loss hy.mem (right_mem_Icc.mpr hlr) hy.mem.2]
  have hc : 2 * (δ / e) ≤ y - x := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀' he).mpr
    linarith only [hx.hit, hy.hit, h.loss hx.mem hy.mem hxy.le]
  obtain ⟨hpx, hxp, hp⟩ := hx.window h hl he.le hL (by linarith only [hroom, ha, hL])
  obtain ⟨hty, hyt, ht⟩ := hy.window h hl he.le hL (by linarith only [hroom, ha, hL, hxy])
  exact ⟨rewind L x, rewind L y, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hroom,
    by linarith only [ha, hxp], by linarith only [hb, hty],
    by linarith only [hc, hpx, hyt], hp, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window
end
