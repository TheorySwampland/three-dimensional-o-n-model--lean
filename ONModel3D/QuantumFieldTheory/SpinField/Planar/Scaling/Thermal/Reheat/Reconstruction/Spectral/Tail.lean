module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral.Node

/-! A real radius smaller than the test radius controls the negative
tail. A larger radius does the same for the positive tail. Both
comparison coefficients decay geometrically in the strip size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral

open Crossing (Sector)

variable {g : Sector} {e : ℝ} {i : Node} {a b : ℕ}

private theorem two_radii {r s t E : ℝ} (hs : 0 < s) (ha : s ≤ r) (hb : r ≤ t) (hr : 0 < r)
    {n : ℕ} (hn : (n:ℝ) < |E|) :
    r ^ E ≤ (s/r)^n * s^E + (r/t)^n * t^E := by
  have ht := hr.trans_le hb
  rcases lt_abs.mp hn with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos ht E), ← Real.div_rpow hr.le ht.le,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one ht).mpr hb) h.le
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hs E), ← Real.rpow_natCast]
    have hh := Real.rpow_le_rpow_of_exponent_ge (div_pos hs hr) ((div_le_one hr).mpr ha)
      (show (n:ℝ) ≤ -E by linarith)
    rw [Real.rpow_neg (div_pos hs hr).le, Real.div_rpow hs.le hr.le,inv_div] at hh
    exact hh

theorem surrounding (i : Node) :
    ∃ a b : ℕ, small a < ‖pointAt i‖ ∧ ‖pointAt i‖ < large b := by
  obtain ⟨a,ha⟩ := (small_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr (node_interior i).1))).exists
  obtain ⟨b,hb⟩ := (large_one.eventually (lt_mem_nhds (node_interior i).2)).exists
  exact ⟨a,b,ha,hb⟩

theorem tail_bound (ha : small a < ‖pointAt i‖) (hb : ‖pointAt i‖ < large b)
    (n : ℕ) (x : region g e) :
    |mode i x - cut n x * mode i x| ≤
      (small a / ‖pointAt i‖)^n * mode (.inr (false,a)) x +
      (‖pointAt i‖ / large b)^n * mode (.inr (true,b)) x := by
  have h₀ := small_pos a
  have h₁ := large_pos b
  have hp := h₀.trans ha
  rw [mode_small,mode_large]
  by_cases hx : x ∈ strip g e n
  · rw [cut_eq hx,one_mul,sub_self,abs_zero]
    positivity
  refine le_trans ?_ ((mode_le i x).trans (two_radii h₀ ha.le hb.le hp (show (n:ℝ) < |x.val.1| from lt_of_not_ge hx)))
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (cut_le n x))]
  exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (cut_nonneg n x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Spectral
