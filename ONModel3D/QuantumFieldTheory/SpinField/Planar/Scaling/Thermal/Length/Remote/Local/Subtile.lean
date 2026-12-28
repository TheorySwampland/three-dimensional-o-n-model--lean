module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Local

/-! A smaller tile inherits the intact region at the full
enlargement factor. Its double tile is inside the original
sampling cube, even for a center close to the edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical
open Current.Twist.Row.Jump (tile mem_tile tile_subset)

variable {N L t r s : ℕ} {c w z : Site}

theorem center_inside (h : tile r c ⊆ tile t z) : c-z ∈ box (3*t) :=
  mem_tile.mp (h (mem_tile.mpr (by simp [mem_box_norm])))

theorem subtile_clear {q : ↥(box N) → ℝ}
    (h : Linear.Clear q (w+z) (L*t)) (hL : 12 ≤ L)
    (hr : 12*r ≤ t) (hc : tile r c ⊆ tile t z) :
    Linear.Clear q (w+c) (L*r) := by
  have hm : 3*t + L*r ≤ L*t := by
    nlinarith only [Nat.mul_le_mul_right t hL,Nat.mul_le_mul_left L hr,Nat.zero_le (L*t)]
  have hs : ‖c-z‖ + (↑(L*r:ℕ):ℝ) ≤ ↑(L*t:ℕ) :=
    (add_le_add (mem_box_norm.mp (center_inside hc)) le_rfl).trans (by exact_mod_cast hm)
  rw [show w+c = w+z+(c-z) by abel]
  exact h.shift hs

theorem double_inside (hL : 12 ≤ L) (ht : L*t ≤ s) (hz : z ∈ box (2*s)) :
    tile (2*t) z ⊆ box (3*s) := by
  apply tile_subset _ hz
  have := (Nat.mul_le_mul_right t hL).trans ht
  omega

theorem subtile_inside (hL : 12 ≤ L) (ht : L*t ≤ s) (hz : z ∈ box (2*s))
    (hr : 12*r ≤ t) (hc : tile r c ⊆ tile t z) :
    tile (2*r) c ⊆ box (3*s) := by
  refine Finset.Subset.trans ?_ (double_inside hL ht hz)
  intro v hv
  have h₀ := norm_le_norm_sub_add (v-z) (c-z)
  rw [sub_sub_sub_cancel_right] at h₀
  apply mem_tile.mpr
  refine mem_box_norm.mpr (h₀.trans
    ((add_le_add (mem_box_norm.mp (mem_tile.mp hv))
      (mem_box_norm.mp (center_inside hc))).trans ?_))
  exact_mod_cast (show 3*(2*r)+3*t ≤ 3*(2*t) by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
