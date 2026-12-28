module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two uses of a finite row in a long window. Both the unused
part of the last tile and the two fixed endpoint margins are paid
only once. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line

open Filter Real
open scoped Topology

variable {β ρ z W B M v u : ℝ}

/-- Any fixed sublinear power loss is smaller than a prescribed
linear budget at sufficiently large scales. -/
theorem power_loss (hρ : ρ < 1) (hβ : 0 < β) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ ρ ≤ β * x := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hρ)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0, ht.eventually_le_const hβ] with x hx hx'
  rw [neg_sub, rpow_sub_one hx.ne', ← mul_div_assoc] at hx'
  exact (div_le_iff₀ hx).mp hx'

/-- A row with pitch W+B, starting at M. The term u includes all
per-tile losses. One additional β pays for the gaps and another for
the endpoints and the unfinished final tile. -/
theorem pack (hz : 0 ≤ z) (hβ : 0 < β) (hu : 0 ≤ u) (hW : 0 < W) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hg : z * B ≤ β * W) (hv : (z - u) * W ≤ v) :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, 0 < n ∧ n * (W + B) + 2 * M ≤ L ∧
      (z - u - 2 * β) * L ≤ n * v := by
  have hp := add_pos_of_pos_of_nonneg hW hB
  filter_upwards [eventually_ge_atTop (W + B + 2 * M),
    eventually_ge_atTop (z * (W + B + 2 * M) / β)] with L hL htail
  let n := ⌊(L - 2 * M) / (W + B)⌋₊
  have he : 1 ≤ (L - 2 * M) / (W + B) := (one_le_div hp).mpr (by linarith only [hL])
  have hl : n * (W + B) ≤ L - 2 * M :=
    (le_div_iff₀ hp).mp (Nat.floor_le (zero_le_one.trans he))
  have hr : L - 2 * M ≤ ((n : ℝ) + 1) * (W + B) :=
    (div_le_iff₀ hp).mp (Nat.lt_floor_add_one _).le
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hs : n * W ≤ L := by linarith only [hl, hM, mul_nonneg hn hB]
  refine ⟨n, Nat.floor_pos.mpr he, by linarith only [hl], ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hr hz, (div_le_iff₀' hβ).mp htail,
    mul_le_mul_of_nonneg_left hg hn, mul_le_mul_of_nonneg_left hv hn,
    mul_le_mul_of_nonneg_left hs hu, mul_le_mul_of_nonneg_left hs hβ.le]

/-- A finite information chain with aligned row comparisons. -/
theorem row {a : ℕ → ℝ} {n : ℕ} (h₀ : a 0 = 0)
    (h : ∀ i < n, a i + v ≤ a (i + 1) + u) :
    n * (v - u) ≤ a n := by
  induction n with
  | zero => simpa using h₀.ge
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Line
