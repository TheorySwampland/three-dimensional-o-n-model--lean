module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Pad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A balanced binary split turns the quadratic cut estimate into a
quadratic bound for the entire word. This suffices for the Ising
subcubic comparison with no uniform constants across pulse geometries. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

variable {d : Path → Path → ℝ} {I : Path → ℝ} {q : ℝ → ℝ} {h K : ℝ}

private theorem halves {m n : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ 2 * m) :
    3 * (m : ℝ)^2 + 3 * (n : ℝ)^2 + ((m : ℝ) + n)^2 ≤ 3 * ((m : ℝ) + n)^2 := by
  have hm : (m : ℝ) ≤ n := by exact_mod_cast h₁
  have hn : (n : ℝ) ≤ 2 * m := by exact_mod_cast h₂
  have hx : 0 ≤ (m : ℝ) * n := by positivity
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n), hx]

/-- Each level of the splitting tree is charged on disjoint subwords.
The number of levels does not enter the quadratic bound. -/
theorem cost_bound (hd : MergeLaw d) (hK : 0 ≤ K)
    (hc : ∀ p r : PulseWord,
      d (pulses p) (pulses r) ≤ K * ((p.length : ℝ) + r.length) ^ 2) (w : PulseWord) :
    cost d (pulses w) ≤ 3 * K * (w.length : ℝ)^2 := by
  suffices ∀ n : ℕ, ∀ a : PulseWord, a.length ≤ n →
      cost d (pulses a) ≤ 3 * K * (a.length : ℝ)^2 from this _ w le_rfl
  intro n
  induction n with
  | zero =>
    intro a ha
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ha)]
    simp [pulses, cost]
  | succ n ih =>
    intro a ha
    by_cases hl : 2 ≤ a.length
    · let p := a.take (a.length / 2)
      let r := a.drop (a.length / 2)
      have hp : p.length = a.length / 2 := by
        simp [p, Nat.div_le_self]
      have hr : r.length = a.length - a.length / 2 := List.length_drop
      have he : p ++ r = a := List.take_append_drop _ _
      rw [← he, pulses_append, hd.cost_append, List.length_append, Nat.cast_add]
      have ht := halves (m := p.length) (n := r.length) (by omega) (by omega)
      linarith only [ih p (by omega), ih r (by omega), hc p r, mul_le_mul_of_nonneg_left ht hK]
    · match a with
      | [] => simp [pulses, cost]
      | [x] =>
        change cost d [.pulse x] ≤ _
        rw [hd.cost_singleton]
        positivity
      | _ :: _ :: _ => simp at hl

/-- The subcubic growth tests are consequences of the cap bound at
one fixed pulse geometry. -/
theorem Motion.growth (a : Motion d I q h) (hq : OrderedArm q) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : Cap I K) : Growth (net d I ∘ pulses) := by
  let B := 4 * h * q (4 * h) + 32 * K
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (hq.nonneg _ (by positivity)))
    (by positivity)
  apply Quadratic.growth
  refine ⟨3 * B + K, 0, fun w hw _ => ?_⟩
  rw [Function.comp_apply, net, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ (hc _ hw))
  rw [abs_of_nonneg (a.merge.cost_nonneg _)]
  exact cost_bound a.merge hB (a.padded hq hh hK hc) w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
