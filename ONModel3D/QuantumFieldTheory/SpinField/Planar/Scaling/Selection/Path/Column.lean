module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Comparison
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed family of column readings detects the speed on steps
above the background. The corrected coordinates can differ from the
readings at second order on all steps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter
open scoped Topology

variable {E A V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {z : ℕ → A} {v : ℕ → V} {R : V →ₗ[ℝ] A}

/-- Here `z i` is the vector of raw column differences, `v i` is the
physical velocity, and `R` includes the fixed logarithmic step. -/
structure Column (l : Filter ℕ) (x : ℕ → E) (w ε : ℕ → ℝ)
    (z : ℕ → A) (v : ℕ → V) (R : V →ₗ[ℝ] A) : Prop where
  near : Tendsto x l (𝓝 0)
  injective : Function.Injective R
  upper : ∃ B ≥ (0 : ℝ), ∀ᶠ i in l, ‖z i‖ ≤ B * w i
  speed : ∃ c > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖v i‖
  response : ∀ η > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i →
    ‖z i - R (v i)‖ ≤ η * w i
  transfer : ∃ K > (0 : ℝ), ∀ᶠ i in l,
    ‖x (i+1) - x i‖ ≤ K * ‖z i‖ + K * w i ^ 2 ∧
    ‖z i‖ ≤ K * ‖x (i+1) - x i‖ + K * w i ^ 2

variable [FiniteDimensional ℝ V]

theorem Column.detect (h : Column l x w ε z v R) :
    ∃ a > (0 : ℝ), ∀ᶠ i in l, 2 * ε i ≤ w i → a * w i ≤ ‖z i‖ := by
  obtain ⟨K, hK, hj⟩ := R.injective_iff_antilipschitz.mp h.injective
  have hK' : 0 < (K : ℝ) := hK
  obtain ⟨c, hc, hv⟩ := h.speed
  have hc' := half_pos (div_pos hc hK')
  refine ⟨_, hc', ?_⟩
  filter_upwards [hv, h.response _ hc'] with i hi he
  intro hlarge
  have hu := hj.le_mul_dist (v i) 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hu
  have hl : c / K * w i ≤ ‖R (v i)‖ := by
    rw [div_mul_eq_mul_div, div_le_iff₀' hK']
    exact (hi hlarge).trans hu
  have hm := he hlarge
  rw [norm_sub_rev] at hm
  linarith only [hl, hm, norm_sub_norm_le (R (v i)) (z i)]

theorem Column.motion (h : Column l x w ε z v R) (hw : Tendsto w l (𝓝 0))
    (hn : ∀ᶠ i in l, 0 ≤ w i) : Motion l x w ε := by
  obtain ⟨K, hK, htr⟩ := h.transfer
  obtain ⟨B, hB, hu⟩ := h.upper
  obtain ⟨a, ha, hl⟩ := h.detect
  refine ⟨h.near, ⟨K * B + K, by positivity, ?_⟩, ⟨a / 2 / K, by positivity, ?_⟩⟩
  · filter_upwards [htr, hu, hn, hw.eventually_le_const zero_lt_one] with i hi hz hw' hi'
    rw [add_mul, mul_assoc]
    exact hi.1.trans (add_le_add (mul_le_mul_of_nonneg_left hz hK.le)
      (mul_le_mul_of_nonneg_left (sq_le hw' hi') hK.le))
  have ht := hw.const_mul K
  rw [mul_zero] at ht
  filter_upwards [htr, hl, hn, ht.eventually_le_const (half_pos ha)] with i hi hz hw' hi'
  intro hlarge
  rw [div_mul_eq_mul_div, div_le_iff₀' hK]
  linarith only [hi.2, hz hlarge, mul_le_mul_of_nonneg_right hi' hw']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
