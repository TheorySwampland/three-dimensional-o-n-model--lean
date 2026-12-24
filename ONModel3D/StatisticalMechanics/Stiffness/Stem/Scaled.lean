module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Centre
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Suitable lengths for the spreading paths around a centre. The side q of the
square of starting points depends only on the precision, and the length of the
paths is a small fraction of the scale, continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open Filter
open scoped Topology

/-- The scales of the paths for a given precision. -/
structure Scaled (ζ a b s : ℝ) (q n H K ρ : ℕ) : Prop where
  pos : 0 < s
  side : 1 ≤ q
  length : 1 ≤ n
  inner : K ≤ ρ
  outer : 2 * n + q + H ≤ ρ
  radius : (ρ : ℝ) ≤ s / 3
  bond : (2 * q + 4 * n) * (2 * b) ≤ ζ / 4 * s
  weight : ((q:ℝ) ^ 2)⁻¹ + 2 / n ≤ ζ / 8
  load : max ((box K).card : ℝ) (32 * n / ζ) ≤ a * s

/-- Suitable scales exist, with a length proportional to s. -/
theorem exists_scaled {ζ a b : ℝ} (hζ : 0 < ζ) (ha : 0 < a) (hb : 0 ≤ b) : ∃ q : ℕ, 1 ≤ q ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ H K : ℕ, ∀ᶠ s : ℝ in atTop, ∃ n : ℕ, ε * s ≤ n ∧
      Scaled ζ a b s q n H K ⌊s / 3⌋₊ := by
  let q := ⌈16 / ζ⌉₊ + 1
  have hq : 1 ≤ q := Nat.le_add_left _ _
  have hq1 : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hqζ : 16 / ζ ≤ q := (Nat.le_ceil _).trans (by simp only [q]; push_cast; linarith only)
  have hqw : ((q:ℝ) ^ 2)⁻¹ ≤ ζ / 16 := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) (hqζ.trans (le_self_pow₀ hq1 two_ne_zero))
  let ε := min (min (a * ζ / 64) (ζ / (128 * (b + 1)))) (1 / 24)
  have hε : 0 < ε := by positivity
  have he1 : 64 * ε ≤ a * ζ := by
    have h : ε ≤ a * ζ / 64 := (min_le_left _ _).trans (min_le_left _ _)
    linarith only [h]
  have he2 : 128 * ε * (b + 1) ≤ ζ := by
    have h : ε ≤ ζ / (128 * (b + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have he3 : ε ≤ 1 / 24 := min_le_right _ _
  refine ⟨q, hq, ε, hε, fun H K => ?_⟩
  filter_upwards [eventually_ge_atTop (1 / ε), eventually_ge_atTop (32 / ζ / ε),
    eventually_ge_atTop (6 * (q + H + 1 : ℝ)), eventually_ge_atTop (3 * (K:ℝ)),
    eventually_ge_atTop (32 * q * b / ζ), eventually_ge_atTop (((box K).card : ℝ) / a),
    eventually_gt_atTop 0] with s h1 h2 h3 h4 h5 h6 hs
  have hεs : 1 ≤ ε * s := by
    have := (div_le_iff₀ hε).mp h1
    linarith only [this]
  have hn1 := Nat.le_ceil (ε * s)
  have hn2 : (⌈ε * s⌉₊ : ℝ) ≤ 2 * (ε * s) := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ ε * s by positivity)).le
    linarith only [this, hεs]
  have hn : 1 ≤ ⌈ε * s⌉₊ := Nat.one_le_iff_ne_zero.mpr fun h0 => by
    rw [h0, Nat.cast_zero] at hn1
    linarith only [hn1, hεs]
  have hn0 : (0:ℝ) < ⌈ε * s⌉₊ := Nat.cast_pos.mpr hn
  refine ⟨⌈ε * s⌉₊, hn1, hs, hq, hn, ?_, ?_, Nat.floor_le (by positivity), ?_, ?_, max_le ?_ ?_⟩
  · exact Nat.le_floor (by linarith only [h4])
  · refine Nat.le_floor ?_
    push_cast
    have := mul_le_mul_of_nonneg_right he3 hs.le
    linarith only [this, hn2, h3]
  · have e1 := (div_le_iff₀ hζ).mp h5
    have e2 := mul_le_mul_of_nonneg_right hn2 hb
    have e3 := mul_le_mul_of_nonneg_right he2 hs.le
    have e4 : 0 ≤ ε * s := by positivity
    linarith only [e1, e2, e3, e4]
  · have e1 := (div_le_iff₀ hε).mp h2
    have e2 : 2 / (⌈ε * s⌉₊ : ℝ) ≤ ζ / 16 := by
      rw [div_le_iff₀ hn0]
      have e3 : 32 / ζ ≤ ⌈ε * s⌉₊ := by linarith only [e1, hn1]
      rw [div_le_iff₀ hζ] at e3
      linarith only [e3]
    linarith only [hqw, e2]
  · exact (div_le_iff₀' ha).mp h6
  · rw [div_le_iff₀ hζ]
    have e1 := mul_le_mul_of_nonneg_right he1 hs.le
    linarith only [e1, hn2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
