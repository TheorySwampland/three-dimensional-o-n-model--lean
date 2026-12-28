module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Block.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two changes of direction of every repeated block, computed
from the actual pulse primitive. At each period boundary both the bend
and drift return to zero. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle

open UniqueCFT.Geometry.Pulse (mean)
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path

variable {h τ u ε : ℝ} {n k j : ℕ}

private theorem blocks_add (n j d : ℕ) : blocks n (j + d) = blocks n j ++ blocks n d := by
  simp [blocks, ← List.flatten_append]

private theorem split (n : ℕ) (hj : j < k) :
    ∃ v, blocks n k = blocks n j ++ (X n ++ Y (2 * n) ++ X n) ++ v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
  refine ⟨blocks n d, ?_⟩
  rw [blocks_add, Nat.succ_eq_add_one, blocks_add]
  simp [blocks, longBlock]

private theorem prefix_value (s : Speed 1 h τ u) (w v : PulseWord) :
    pathBend h τ u (pulses (w ++ v)) (h * w.length) = charge w * (mean τ u * h) ∧
    pathDrift h τ u (pulses (w ++ v)) (h * w.length) = PulseWord.area w * h * (mean τ u * h) := by
  obtain ⟨hb, hd⟩ := before u (pulses v) s.step s.shoulder s.short (mul_pos s.shoulder s.step).le
  obtain ⟨he, hf⟩ := trajectory_end u (pulses w) s.step s.shoulder s.short
  rw [← duration_word, pulses_append, pathBend_append, pathDrift_append,
    sub_self, hb, hd, he, hf, add_zero, add_zero]
  simp only [endBend, endDrift, coords, endpoint_pulses, and_self]

theorem boundary (s : Speed 1 h τ u) (n : ℕ) (hj : j ≤ k) :
    pathBend h τ u (pulses (blocks n k)) (start (4 * h * n) j) = 0 ∧
    pathDrift h τ u (pulses (blocks n k)) (start (4 * h * n) j) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [start, ← block_time, blocks_add]
  have hw := pure_blocks n j
  simpa only [hw.1, hw.2, Int.cast_zero, zero_mul] using
    prefix_value s (blocks n j) (blocks n d)

theorem mean_eq (he : ε < 1 / 4) : mean (ε / 4) (1 - margin ε) = 1 - ε := by
  have hd : 0 < 2 - ε := by linarith
  unfold mean margin
  field_simp
  ring

variable (s : Speed 1 h (ε / 4) (1 - margin ε))

include s in
theorem bend_early (he : ε < 1 / 4) (n : ℕ) (hj : j < k) :
    pathBend h (ε / 4) (1 - margin ε) (pulses (blocks n k)) (early (4 * h * n) j) =
      (1 - ε) * (4 * h * n) / 4 := by
  obtain ⟨v, hv⟩ := split n hj
  have hlen : early (4 * h * n) j = h * (blocks n j ++ X n).length := by
    simp only [early, start, List.length_append, X, List.length_replicate, length_blocks,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hc : charge (X n) = n := by simp [X, charge, List.count_replicate]
  rw [hv, show blocks n j ++ (X n ++ Y (2 * n) ++ X n) ++ v =
    (blocks n j ++ X n) ++ (Y (2 * n) ++ X n ++ v) by simp [List.append_assoc],
    hlen, (prefix_value s _ _).1, charge_append, charge_blocks, zero_add, hc, mean_eq he,
    Int.cast_natCast]
  ring

include s in
theorem bend_late (he : ε < 1 / 4) (n : ℕ) (hj : j < k) :
    pathBend h (ε / 4) (1 - margin ε) (pulses (blocks n k)) (late (4 * h * n) j) =
      -((1 - ε) * (4 * h * n) / 4) := by
  obtain ⟨v, hv⟩ := split n hj
  have hlen : late (4 * h * n) j = h * (blocks n j ++ (X n ++ Y (2 * n))).length := by
    simp only [late, start, List.length_append, X, Y, List.length_replicate, length_blocks,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hc : charge (X n ++ Y (2 * n)) = -(n : ℤ) := by
    simp [X, Y, charge, List.count_replicate]
    omega
  rw [hv, show blocks n j ++ (X n ++ Y (2 * n) ++ X n) ++ v =
    (blocks n j ++ (X n ++ Y (2 * n))) ++ (X n ++ v) by simp [List.append_assoc],
    hlen, (prefix_value s _ _).1, charge_append, charge_blocks, zero_add, hc, mean_eq he,
    Int.cast_neg, Int.cast_natCast]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cycle
