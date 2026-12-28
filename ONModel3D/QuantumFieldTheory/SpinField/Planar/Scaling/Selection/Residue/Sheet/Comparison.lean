module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A square-root distance input on logarithmic windows suffices to
compare with the actual speed alone. The discount is fixed before the
number of shifts. The constant in the shift error can then depend on
that number. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet

open Filter Real
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E]

/-- A family of comparisons with the same stationary law throughout
each window. The floor a will be a fixed power of the actual speed. -/
structure Comparison (l : Filter ι) (γ : ℝ) (a e : ι → ℝ)
    (d : ι → ℤ → ℝ) (y : ι → ℤ → E) : Prop where
  discount : 0 < γ
  small : Tendsto e l (𝓝 0)
  window : ∀ᶠ i in l, Window (d i) γ (a i) (e i)
  detector : ∃ B ≥ (0:ℝ), ∀ᶠ i in l, ∀ j, offset γ j ≤ span (a i) → ‖y i j‖ ≤ B * d i j
  recover : ∃ A ≥ (0:ℝ), ∀ᶠ i in l, ∀ j H, Admissible (d i) γ (a i) (e i) j H →
    d i j ≤ A * (‖y i j‖ + H ^ 2)
  shift : ∀ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ i in l, ∀ j H, Admissible (d i) γ (a i) (e i) j H →
    ∀ t : ℤ, t.natAbs ≤ N → ‖y i (j+t) - y i j‖ ≤ ‖y i j‖ / 2 + C * H ^ 2

namespace Comparison

variable {l : Filter ι} {γ : ℝ} {a e : ι → ℝ} {d : ι → ℤ → ℝ} {y : ι → ℤ → E}
  (h : Comparison l γ a e d y)
include h

theorem center :
    ∃ A ≥ (0:ℝ), ∀ᶠ i in l, ∃ H, Admissible (d i) γ (a i) (e i) 0 H ∧
      H ≤ a i + A * ‖y i 0‖ := by
  obtain ⟨A, hA, hr⟩ := h.recover
  obtain ⟨B, hB, hd⟩ := h.detector
  obtain ⟨N, hN⟩ := exists_offset h.discount A B
  obtain ⟨C, hC, hm⟩ := h.shift N
  have hu := h.small.const_mul (A * (1 + 2*C))
  rw [mul_zero] at hu
  refine ⟨4 * A, by positivity, ?_⟩
  filter_upwards [h.window, hd, hr, hm,
    hu.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with i hw ht hs hk he
  obtain ⟨p, j, hp⟩ := hw.peak
  exact ⟨p, hp.center, hp.control hA hB hC he hN ht hs hk⟩

theorem distance {v : ι → ℝ} (hv : ∃ B > (0:ℝ), ∀ᶠ i in l, ∀ H,
    Admissible (d i) γ (a i) (e i) 0 H → v i ≤ B * (‖y i 0‖ + H ^ 2)) :
    ∃ K > (0:ℝ), ∀ᶠ i in l, v i ≤ K * (‖y i 0‖ + a i) := by
  obtain ⟨A, hA, hc⟩ := h.center
  obtain ⟨B, hB, hb⟩ := hv
  refine ⟨B * (1+A), by positivity, ?_⟩
  filter_upwards [h.window, hc, hb] with i hw hi ht
  obtain ⟨H, hg, hn⟩ := hi
  have hH := hw.positive.trans_le hg.floor
  have hp : H ^ 2 ≤ H := by
    rw [sq]
    exact mul_le_of_le_one_left hH.le (hg.upper.trans
      (hw.small.trans (exp_le_one_iff.mpr (by norm_num))))
  apply (ht H hg).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by
    linarith only [hp.trans hn, mul_nonneg hA hw.positive.le]) hB.le

/-- Pass a relative detector error, or the error against any fixed
column response, through the same peak. -/
theorem relative {v : ι → ℝ} (hv : ∀ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ i in l, ∀ H,
    Admissible (d i) γ (a i) (e i) 0 H → v i ≤ δ * ‖y i 0‖ + B * H ^ 2) :
    ∀ ε > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ i in l, v i ≤ ε * ‖y i 0‖ + K * a i := by
  intro ε hε
  obtain ⟨A, hA, hc⟩ := h.center
  obtain ⟨B, hB, hb⟩ := hv _ (half_pos hε)
  have hu := (h.small.const_mul B).mul_const A
  rw [mul_zero, zero_mul] at hu
  refine ⟨B, hB, ?_⟩
  filter_upwards [h.window, hc, hb, hu.eventually_le_const (half_pos hε)] with i hw hi ht hs
  obtain ⟨H, hg, hn⟩ := hi
  have hH := hw.positive.trans_le hg.floor
  have hp : H ^ 2 ≤ e i * (a i + A * ‖y i 0‖) := by
    rw [sq]
    exact mul_le_mul hg.upper hn hH.le (hH.le.trans hg.upper)
  have he := hw.small.trans (exp_le_one_iff.mpr (by norm_num))
  linarith only [ht _ hg, mul_le_mul_of_nonneg_left hp hB.le,
    mul_le_mul_of_nonneg_right hs (norm_nonneg (y i 0)),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw.positive.le he) hB.le]

end Comparison
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet
end
