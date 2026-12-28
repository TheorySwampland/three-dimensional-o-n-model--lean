module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Motion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The short comparison uses just the period, its opposite, and three
eight-pulse concatenations. Extend each of the three constituent cuts
until the words on both sides are horizontal. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

def opposite : PulseWord := [false, true, true, false]

/-- The cap estimate is used on these five words only. -/
structure Short (I : Path → ℝ) (b : ℝ) : Prop where
  primary : |I (pulses period)| ≤ b
  secondary : |I (pulses opposite)| ≤ b
  forward : |I (pulses (period ++ opposite))| ≤ b
  backward : |I (pulses (opposite ++ period))| ≤ b
  double : |I (pulses (opposite ++ opposite))| ≤ b

variable {d : Path → Path → ℝ} {I : Path → ℝ} {q : ℝ → ℝ} {h b C ε : ℝ}

namespace Motion

private theorem join_le (a : Motion d I q h) {p r : PulseWord}
    (hp : endpoint (pulses p) = horizontal (4 * 1))
    (hr : endpoint (pulses r) = horizontal (4 * 1))
    (h₁ : |I (pulses p)| ≤ b) (h₂ : |I (pulses r)| ≤ b)
    (h₃ : |I (pulses (p ++ r))| ≤ b) :
    d (pulses p) (pulses r) ≤ 8 * h * (q (4 * h) - q (8 * h)) + 3 * b := by
  have hc := a.cut_le (m := 1) (n := 1) hp hr
  rw [pulses_append] at h₃
  simp only [value, Nat.cast_add, Nat.cast_one, mul_one,
    show 4 * h * (1 + 1 : ℝ) = 8 * h by ring] at hc
  linarith only [hc, (abs_le.mp h₁).1, (abs_le.mp h₂).1, (abs_le.mp h₃).2]

/-- Three full cuts cost three copies of the straight-arm second
difference and nine cap terms. The last cap term converts cost to net. -/
theorem short (a : Motion d I q h) (hs : Short I b) :
    net d I (pulses period) ≤ 24 * h * (q (4 * h) - q (8 * h)) + 10 * b := by
  have hp : endpoint (pulses period) = horizontal (4 * 1) := by decide
  have hr : endpoint (pulses opposite) = horizontal (4 * 1) := by decide
  have hx : d (pulses [true]) (pulses [false]) ≤ d (pulses period) (pulses opposite) :=
    a.extend [true, false, false] [true] [false] [true, true, false]
  have hy : d (pulses [false]) (pulses [true]) ≤ d (pulses opposite) (pulses period) :=
    a.extend [false, true, true] [false] [true] [false, false, true]
  have hz : d (pulses xy) (pulses yx) ≤ d (pulses opposite) (pulses opposite) :=
    a.extend [false, true] xy yx [true, false]
  have hc := a.merge.cost_append (pulses xy) (pulses yx)
  change cost d (pulses period) =
    cost d [.pulse false] + d (pulses [true]) (pulses [false]) +
      (cost d [.pulse true] + d (pulses [false]) (pulses [true])) +
      d (pulses xy) (pulses yx) at hc
  rw [a.merge.cost_singleton, a.merge.cost_singleton] at hc
  rw [net, hc]
  linarith only [hx.trans (a.join_le hp hr hs.primary hs.secondary hs.forward),
    hy.trans (a.join_le hr hp hs.secondary hs.primary hs.backward),
    hz.trans (a.join_le hr hr hs.secondary hs.secondary hs.double), (abs_le.mp hs.primary).1]

/-- The factor six is retained exactly after dividing by the physical
duration of one period. -/
theorem short_rate (a : Motion d I q h) (hh : 0 < h) (hε : 0 < ε)
    (hs : Short I (C * h ^ 2 / ε)) :
    net d I (pulses period) / (4 * h) ≤
      6 * (q (4 * h) - q (8 * h)) + (5 / 2) * C * h / ε := by
  apply (div_le_iff₀ (by linarith : 0 < 4 * h)).mpr
  refine (a.short hs).trans_eq ?_
  field_simp
  ring

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
