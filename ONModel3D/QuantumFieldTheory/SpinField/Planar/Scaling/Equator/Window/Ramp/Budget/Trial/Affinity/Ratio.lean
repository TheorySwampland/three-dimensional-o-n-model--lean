module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Swap

/-! # Cancel the reference ends in the two product inequalities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

variable {a b c d l r s t Z K : ℝ}

/-- Here a,b are the two marginal sums, c,d their values at the
constant pins, and t the two-ended sum at constant pins. -/
theorem high (hc : 0 < c) (hd : 0 < d) (hk : 0 < K) (hz : 0 < Z)
    (hs : 0 < s) (hr : 0 < r) (hl : 0 < l)
    (h : t * s ≤ r * l)
    (hu : c * d ≤ K * (t * Z)) (hv : l * Z ≤ K * (a * d))
    (hw : r * Z ≤ K * (c * b)) :
    s * Z ≤ K^3 * (a * b) := by
  apply le_of_mul_le_mul_left _ (mul_pos hc hd)
  have hp := (mul_pos hr hz).le.trans hw
  calc
    _ ≤ K * (t * Z) * (s * Z) := mul_le_mul_of_nonneg_right hu (mul_pos hs hz).le
    _ = K * Z^2 * (t * s) := by ring
    _ ≤ K * Z^2 * (r * l) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = K * ((r * Z) * (l * Z)) := by ring
    _ ≤ K * (K * (c * b) * (K * (a * d))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hw hv (mul_pos hl hz).le hp) hk.le
    _ = _ := by ring

theorem low (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hz : 0 < Z) (hs : 0 < s)
    (h : l * r ≤ t * s)
    (hu : t * Z ≤ K * (c * d)) (hv : a * d ≤ K * (l * Z))
    (hw : c * b ≤ K * (r * Z)) :
    a * b ≤ K^3 * (s * Z) := by
  apply le_of_mul_le_mul_left _ (mul_pos hc hd)
  have hp := (mul_pos ha hd).le.trans hv
  calc
    _ = (a * d) * (c * b) := by ring
    _ ≤ K * (l * Z) * (K * (r * Z)) :=
      mul_le_mul hv hw (mul_pos hc hb).le hp
    _ = (K*Z)^2 * (l * r) := by ring
    _ ≤ (K*Z)^2 * (t * s) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = K^2 * (t * Z) * (s * Z) := by ring
    _ ≤ K^2 * (K * (c * d)) * (s * Z) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) (mul_pos hs hz).le
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
