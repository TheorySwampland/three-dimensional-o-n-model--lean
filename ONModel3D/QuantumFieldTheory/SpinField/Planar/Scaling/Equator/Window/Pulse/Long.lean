module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Growth
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Repeat one balanced block before taking either large-length limit.
The entire repeated word is again a balanced palindrome, so the
subcubic comparison applies in one step to all repetitions together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

def blocks (n k : ℕ) : PulseWord := (List.replicate k (longBlock n)).flatten

private theorem blocks_succ (n k : ℕ) :
    blocks n (k + 1) = longBlock n ++ blocks n k := by
  simp [blocks, List.replicate_succ]

theorem length_blocks (n k : ℕ) : (blocks n k).length = 4 * (n * k) := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [blocks_succ, List.length_append, length_longBlock, ih]
    ring

theorem reverse_blocks (n k : ℕ) : (blocks n k).reverse = blocks n k := by
  simp [blocks, List.reverse_flatten, reverse_longBlock]

theorem charge_blocks (n k : ℕ) : charge (blocks n k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blocks_succ, charge_append, charge_longBlock, ih, add_zero]

def rate (I : Path → ℝ) (h : ℝ) (n k : ℕ) : ℝ :=
  I (pulses (blocks n k)) / (4 * h * n * k)

/-- Only one size and repetition count are needed at each tolerance,
both at the same fixed h and ε. -/
def Long (I : Path → ℝ) (h ε z C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
    rate I h n k ≤ -z + C * √ε + δ

variable {d : Path → Path → ℝ} {I : Path → ℝ} {q : ℝ → ℝ} {h K z ε C : ℝ}

namespace Motion

/-- Signed net cost of all blocks, before dropping the nonnegative
cost of the long path or the terminal finite-arm value. -/
theorem block_identity (a : Motion d I q h) (hg : Growth (net d I ∘ pulses))
    (n k : ℕ) :
    cost d (pulses (blocks n k)) - I (pulses (blocks n k)) =
      cost d (flats (n * k)) + (n : ℝ) * k * net d I (pulses period) := by
  have hl : Path.Local (net d I) := a.change.full
  have he := Locality.palindrome_eq hl.locality hg (reverse_blocks n k) (reverse_longBlock (n*k))
    (charge_blocks n k) (charge_longBlock (n*k))
    ((length_blocks n k).trans (length_longBlock (n*k)).symm)
  have hz : net d I [.flat] = 0 := by
    rw [net, a.merge.cost_singleton, show I [.flat] = 0 from a.flat 1, sub_zero]
  have hb := hl.longBlock hg (n * k)
  rw [hz, sub_zero, Nat.cast_mul, show net d I (flats (n * k)) = cost d (flats (n * k)) by
    rw [net, a.flat, sub_zero]] at hb
  exact he.trans hb

/-- The lower bound on a period is valid at each finite size. -/
theorem balance (a : Motion d I q h) (hq : OrderedArm q) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : Cap I K) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    0 ≤ q (4 * h) + net d I (pulses period) / (4 * h) + rate I h n k := by
  have he := a.block_identity (a.growth hq hh hK hc) n k
  have hf := a.flat_le hq.nonneg hh (n * k)
  rw [Nat.cast_mul] at hf
  have hpos : 0 < 4 * h * n * k := by positivity
  refine (mul_nonneg_iff_of_pos_right hpos).mp ?_
  rw [rate, add_mul, div_mul_cancel₀ _ hpos.ne']
  rw [show (q (4 * h) + net d I (pulses period) / (4 * h)) * (4 * h * n * k) =
    (n : ℝ) * k * (4 * h * q (4 * h)) + n * k * net d I (pulses period) by
      field_simp]
  linarith only [he, hf, a.merge.cost_nonneg (pulses (blocks n k))]

theorem long_rate (a : Motion d I q h) (hq : OrderedArm q) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : Cap I K) (hl : Long I h ε z C) :
    z ≤ q (4 * h) + net d I (pulses period) / (4 * h) + C * √ε := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n, k, hn, hk, hnk⟩ := hl δ hδ
  linarith only [a.balance hq hh hK hc hn hk, hnk]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
end
