module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Four-point separation across a turn. Subtract the two mixed gaps
from the original gap and the gap on an aligned pair. The remaining
term is the product of the two oriented transverse distances. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle

open UniqueCFT.Geometry.Pulse (Rails)
open UniqueCFT.Geometry.Pulse.Short Set Metric

variable {L T ε η m x y u v D : ℝ} {k : ℕ} {i : Rails 2 L}

private theorem gap (t : Tracks i η m) (x y : ℝ) :
    7 / 4 ≤ i.k y - i.g x + (x - y) ^ 2 / 2 := by
  let p := t.top.coord.symm x
  let q := t.bottom.coord.symm y
  have h := t.gap p q
  rw [show t.top.coord p = x from t.top.coord.apply_symm_apply x,
    show t.bottom.coord q = y from t.bottom.coord.apply_symm_apply y] at h
  linarith only [h, mul_nonneg t.top.fraction.le (sq_nonneg (p - q))]

def Aligned (i : Rails 2 L) (u v : ℝ) : Prop :=
  i.k v - i.g u + (u - v) ^ 2 / 2 = 2

theorem four (t : Tracks i η m) (hu : Aligned i u v) (h : D ^ 2 ≤ (x - u) * (v - y)) :
    D ^ 2 ≤ i.k y - i.g x + (x - y) ^ 2 / 2 := by
  unfold Aligned at hu
  linarith only [gap t x v, gap t u y, hu, h]

private theorem away (b : Marks L T ε) (hx : D < b.distance x)
    (hu : u ∈ b.spread 0) : D < |x - u| :=
  hx.trans_le ((infDist_le_dist_of_mem hu).trans_eq (Real.dist_eq x u))

variable (c : Cycle T ε k)

theorem far {j : Rails 2 (T * k)} (t : Tracks j η m)
    (hl : ∀ f : Fin k, Aligned j (left T ε f) (start T f + width T ε))
    (hr : ∀ f : Fin k, Aligned j (right T ε f) (finish T f - width T ε))
    (hD : 0 < D) (hy : y ∈ Icc 0 (T * k))
    (h₁ : D < c.top.distance x) (h₂ : D < c.bottom.distance y) :
    D ^ 2 ≤ j.k y - j.g x + (x - y) ^ 2 / 2 := by
  obtain ⟨f, hfa, hfb⟩ := index c.count hy
  have h₀ := c.width_bounds.1
  have hl' : start T f + width T ε < y := by
    by_contra! hn
    have he := away c.bottom h₂ (c.bottom_left (j := f) ⟨hfa, hn⟩)
    rw [sub_self, abs_zero] at he
    exact hD.not_ge he.le
  have hr' : y < finish T f - width T ε := by
    by_contra! hn
    have he := away c.bottom h₂ (c.bottom_right (j := f) ⟨hn, hfb⟩)
    rw [sub_self, abs_zero] at he
    exact hD.not_ge he.le
  have hout : x ∉ Icc (left T ε f) (right T ε f) := by
    intro hx
    have he := away c.top h₁ (c.top_mem (j := f) hx)
    rw [sub_self, abs_zero] at he
    exact hD.not_ge he.le
  have hlr : left T ε f ≤ right T ε f := by
    unfold left right
    linarith only [h₀]
  rcases not_and_or.mp hout with h | h
  · have hu := away c.top h₁ (c.top_mem (j := f) (left_mem_Icc.mpr hlr))
    have hv := away c.bottom h₂ (c.bottom_left (j := f)
      (right_mem_Icc.mpr (le_add_of_nonneg_right h₀)))
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hu
    rw [abs_of_nonneg (sub_nonneg.mpr hl'.le)] at hv
    apply four t (hl f)
    linarith only [mul_le_mul hu.le hv.le hD.le (hD.trans hu).le]
  · have hu := away c.top h₁ (c.top_mem (j := f) (right_mem_Icc.mpr hlr))
    have hv := away c.bottom h₂ (c.bottom_right (j := f)
      (left_mem_Icc.mpr (sub_le_self _ h₀)))
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hr'.le)] at hv
    apply four t (hr f)
    linarith only [mul_le_mul hu.le hv.le hD.le (hD.trans hu).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle
