module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Tail

/-! Iterate the cut estimate in blocks of width r + 1.
See continuity/cut.md, lines 115–125, and os/vector/fixed.md, lines 44–54. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

variable (N : ℕ+) {β θ : ℝ} (hb : 0 ≤ β) (L : Side) {r : ℕ}

include hb in
theorem chi_geometric (ht : 0 ≤ θ) (hs : θ < 1)
    (hc : ∀ m : ℕ, tail N β L (m+(r+1)) ≤ θ * tail N β L m) :
    chi N β L ≤ ((box (r+1)).card : ℝ) / (1-θ) := by
  have h := hc 0
  rw [zero_add] at h
  rw [le_div_iff₀ (sub_pos.mpr hs), mul_sub, mul_one, mul_comm _ θ, sub_le_iff_le_add]
  exact (chi_le_add_tail N hb L (r+1)).trans (add_le_add le_rfl
    (h.trans (mul_le_mul_of_nonneg_left (tail_le_chi N hb L 0) ht)))

include hb in
theorem tail_geometric (ht : 0 ≤ θ) (hs : θ < 1)
    (hc : ∀ m : ℕ, tail N β L (m+(r+1)) ≤ θ * tail N β L m) (k : ℕ) :
    tail N β L (k*(r+1)) ≤ θ^k * (((box (r+1)).card : ℝ) / (1-θ)) := by
  induction k with
  | zero =>
    rw [zero_mul, pow_zero, one_mul]
    exact (tail_le_chi N hb L 0).trans (chi_geometric N hb L ht hs hc)
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ', mul_assoc]
    exact (hc _).trans (mul_le_mul_of_nonneg_left ih ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
