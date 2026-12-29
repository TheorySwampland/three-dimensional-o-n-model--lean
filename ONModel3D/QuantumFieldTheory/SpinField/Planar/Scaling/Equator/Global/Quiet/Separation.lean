module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Symmetric
import Mathlib.Tactic.Linarith

/-! Even for a long base arc, one can shorten the base to one slot
and move its remainder to the right end. The two additions of the
original test remain inside the two new test regions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set Real
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop
open Loop

variable {d r h u : ℝ} {z w : ℂ}

theorem separated (hg : Gap d r) (hh : 0 < h) (hu : h ≤ u) (ht : h + u + h ≤ π + π/2)
    (hz : z ∈ (Lattice.ends d r h u h).left)
    (hw : w ∈ (Lattice.ends d r h u h).right) :
    r/16 * sin h ≤ dist z w := by
  have he : h + h + u = h + u + h := by ring
  refine Lattice.Direction.distance hg hh.le hh.le (show h+h+u ≤ π + π/2 by rwa [he]) ?_ ?_
  · have hz' : z ∉ region d r h (h+u+h) := hz.2
    obtain ⟨a, ⟨ha, ha'⟩, hd⟩ := ArcLoop.mem.mp hz.1
    have hlt : a < h := lt_of_not_ge fun hge => hz'
      (ArcLoop.mem.mpr ⟨a, ⟨hge, ha'.trans (le_add_of_nonneg_right hh.le)⟩, hd⟩)
    refine ⟨ArcLoop.mem.mpr ⟨a, ⟨ha, hlt.le.trans (le_add_of_nonneg_right hh.le)⟩, hd⟩, ?_⟩
    rwa [he]
  · refine ⟨?_, fun hw' => hw.2 ?_⟩
    · rw [he]
      exact hw.1
    · obtain ⟨a, ⟨ha, ha'⟩, hd⟩ := ArcLoop.mem.mp hw'
      exact ArcLoop.mem.mpr ⟨a, ⟨ha, ha'.trans (add_le_add_right hu h)⟩, hd⟩

theorem gap {n k : ℕ} (hg : Gap d r) (hn : 0 < n) (hk : 0 < k) (hm : k+2 ≤ 12*n) :
    let h := Loop.arc n
    let e := Lattice.ends d r h (k * h) h
    0 < r/16 * sin h ∧ ∀ z ∈ e.left, ∀ w ∈ e.right, r/16 * sin h ≤ dist z w := by
  have ha := Lattice.angle_pos hn
  have hq := le_mul_of_one_le_left ha.le (Nat.one_le_cast.mpr hn)
  rw [Lattice.width hn, angleWidth] at hq
  have hs := sin_pos_of_pos_of_lt_pi ha (by linarith only [hq, pi_pos])
  exact ⟨mul_pos (div_pos hg.pos (by norm_num)) hs, fun _ hz _ hw =>
    separated hg ha (le_mul_of_one_le_left ha.le (Nat.one_le_cast.mpr hk)) (total hn hm) hz hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
