module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.Tactic.Linarith

/-! Locate a positive angle between geometrically shrinking
apertures. A bound linear in the index is sufficient and no lower
bound on the ratio of two successive apertures is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- The largest aperture starts the table and the remaining apertures
shrink at least geometrically. -/
structure Geometric (b : ℕ → ℝ) (B : ℝ) : Prop where
  start : b 0 = B
  rate : ∃ d : ℝ, 0 < d ∧ ∀ k, Real.log (b k) + d * k ≤ 0

variable {B : ℝ} {b : ℕ → ℝ}

/-- It suffices to pay a constant for each angular band. -/
def Linear (V : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ k s, |V k s s| ≤ A * ((k : ℝ) + 1)

private theorem bracket (hb : Aperture b B) (h : Geometric b B) {u : ℝ} (hu : u ∈ Ioc 0 B) :
    ∃ k : ℕ, b (k+1) ≤ u ∧ u ≤ b k := by
  have he : ∃ k, b k < u :=
    ((hb.small.mono_right nhdsWithin_le_nhds).eventually_lt_const hu.1).exists
  have ht := Nat.find_spec he
  cases hf : Nat.find he with
  | zero =>
      rw [hf, h.start] at ht
      exact (hu.2.not_gt ht).elim
  | succ k =>
      rw [hf] at ht
      exact ⟨k, ht.le, le_of_not_gt (Nat.find_min he (show k < Nat.find he by
        rw [hf]
        exact Nat.lt_succ_self _))⟩

theorem Geometric.index (h : Geometric b B) (hb : Aperture b B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Ioc 0 B, ∃ k : ℕ,
      b (k+1) ≤ u ∧ u ≤ b k ∧ (k : ℝ) + 2 ≤ D * (1 + |Real.log u|) := by
  obtain ⟨d, hd, he⟩ := h.rate
  refine ⟨d⁻¹ + 2, add_nonneg (inv_nonneg.mpr hd.le) zero_le_two, fun u hu => ?_⟩
  obtain ⟨k, hk, hu'⟩ := bracket hb h hu
  refine ⟨k, hk, hu', ?_⟩
  have hl := Real.log_le_log hu.1 hu'
  have hn : (k : ℝ) ≤ d⁻¹ * |Real.log u| := by
    rw [← div_eq_inv_mul, le_div_iff₀ hd]
    linarith only [he k, hl, neg_le_abs (Real.log u)]
  linarith only [hn, inv_nonneg.mpr hd.le, abs_nonneg (Real.log u)]

/-- The dyadic sequence and every faster decreasing sequence are
admissible as soon as they start below one. -/
theorem geometric_of_ratio {r : ℝ} (hb : Aperture b B) (hB : B ≤ 1) (h₀ : b 0 = B)
    (hr : 0 < r) (hr' : r < 1) (hstep : ∀ k, b (k+1) ≤ r * b k) :
    Geometric b B := by
  refine ⟨h₀, -Real.log r, neg_pos.mpr (Real.log_neg hr hr'), ?_⟩
  intro k
  induction k with
  | zero =>
      simpa only [Nat.cast_zero, mul_zero, add_zero] using
        Real.log_nonpos (hb.valid 0).1.le ((hb.valid 0).2.trans hB)
  | succ k ih =>
      have hh := Real.log_le_log (hb.valid (k+1)).1 (hstep k)
      rw [Real.log_mul hr.ne' (hb.valid k).1.ne'] at hh
      rw [Nat.cast_succ]
      linarith only [ih, hh]

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
