module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Long
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Converting estimates on repeated long blocks to finite pulse tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Filter UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

/-- Repeat the balanced block of length `4*n` exactly `m` times. -/
def blocks (n m : ℕ) : UniqueCFT.Entropy.PulseWord := (List.replicate m (longBlock n)).flatten

theorem blocks_succ (n m : ℕ) : blocks n (m+1) = longBlock n ++ blocks n m := by
  simp [blocks, List.replicate_succ]

theorem reverse_blocks (n m : ℕ) : (blocks n m).reverse = blocks n m := by
  simp [blocks, List.reverse_flatten, reverse_longBlock]

theorem charge_blocks (n m : ℕ) : charge (blocks n m) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [blocks_succ, charge_longBlock, ih]

theorem length_blocks (n m : ℕ) : (blocks n m).length = 4 * (n*m) := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks_succ, List.length_append, length_longBlock, ih]
    ring

variable {I : Path → ℝ} {h b : ℝ}

theorem cap_of_blocks (hh : 0 < h)
    (ha : ∀ δ > (0:ℝ), ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, 0 < m ∧
      I (pulses (blocks n m)) / (4*n*h*m) ≤ b + δ) : Cap I h b := by
  intro δ hδ
  obtain ⟨n, hn, m, hm, hi⟩ := ha δ hδ
  refine ⟨n*m, blocks n m, Nat.mul_pos hn hm, reverse_blocks n m, charge_blocks n m,
    length_blocks n m, ?_⟩
  apply ((div_le_iff₀ (by positivity)).mp hi).trans_eq
  rw [Nat.cast_mul]
  ring

/-- First send the repeat count to infinity, then take arbitrarily large even block indices. -/
theorem cap_of_eventually (hh : 0 < h)
    (ha : ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, Even n → ∀ᶠ m : ℕ in atTop,
      I (pulses (blocks n m)) / (4*n*h*m) ≤ b + δ) : Cap I h b := by
  apply cap_of_blocks hh
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha δ hδ)
  have hlarge := hN (2*(N+1)) (by omega) (even_two_mul _)
  obtain ⟨m, hm, hi⟩ := ((eventually_gt_atTop 0).and hlarge).exists
  exact ⟨2*(N+1), by omega, m, hm, hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
