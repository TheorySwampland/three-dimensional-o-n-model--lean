module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess.Pressure
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replicate one central insertion, leaving the original partition in the denominator. The outer layer cost is fixed during replication and disappears in the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess

open Filter
open scoped Topology

/-- The logarithm `b m` uses 2m copies of one reflection-invariant layer.
The logarithm `c m` places m such copies between a fixed pair of reflected wings.
All remaining insertions may stay in the wings. -/
structure Copies (b c : ℕ → ℝ) : Prop where
  repeated : Strip b
  reflect : ∀ m, 0 < m → 2*c m ≤ c 0 + c (2*m)
  remove : ∃ C, ∀ m, 0 < m → c (2*m) ≤ b m + C

variable {b c : ℕ → ℝ} (h : Copies b c)

include h

theorem Copies.double (k : ℕ) :
    (2:ℝ)^k * (c 1 - c 0) ≤ c (2^k) - c 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := h.reflect (2^k) (pow_pos (by decide) _)
    rw [pow_succ',pow_succ']
    linarith only [ih,ht]

theorem Copies.center : c 1 - c 0 ≤ pressure b / 2 := by
  obtain ⟨C,hC⟩ := h.remove
  by_contra! ht
  have hp : 0 < 2 * (c 1 - c 0) - pressure b := by linarith only [ht]
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).eventually_gt_atTop
    ((C - c 0) / (2 * (c 1 - c 0) - pressure b))).exists
  have hu := hC (2^k) (pow_pos (by decide) _)
  have hb := h.repeated.at_most (2^k)
  have hl := h.double (k+1)
  rw [pow_succ',pow_succ'] at hl
  rw [Nat.cast_pow,Nat.cast_ofNat] at hb
  linarith only [hl,hu,hb,(div_lt_iff₀ hp).mp hk]

omit h in
theorem Strip.normalized {a f : ℕ → ℝ} {S r : ℝ} (ha : Strip a) (k : ℕ)
    (hf : ∀ n, f n ≤ a n + S) (hr : S - k * pressure a < r) :
    ∀ᶠ n in atTop, f n - a (n+k) < r := by
  have ht (j : ℕ) : Tendsto (fun n => a (n+j) - a n) atTop (𝓝 (j * pressure a)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hu := ha.increment.comp (tendsto_add_atTop_nat j)
      rw [Nat.cast_succ,add_mul,one_mul]
      refine (ih.add hu).congr fun n => ?_
      simp only [Function.comp_apply,Nat.add_assoc]
      ring
  filter_upwards [(ht k).eventually_const_lt
    (show S - r < k * pressure a by linarith only [hr])] with n hn
  linarith only [hf n,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Chess
end
