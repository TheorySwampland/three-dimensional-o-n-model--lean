module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pad both sides of a cut to horizontal words by reflecting a
charge-balanced extension. A quadratic upper bound for the cap on
horizontal words then controls arbitrary binary cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

private theorem neg_charge (p : PulseWord) : charge (p.map Bool.not) = -charge p := by
  induction p with
  | nil => simp
  | cons i p ih =>
    rw [List.map_cons, charge_cons, ih, charge_cons]
    cases i <;> simp [sign] <;> ring

private theorem right_pad (p : PulseWord) :
    ∃ b : PulseWord, Pure (p ++ b) ∧ (p ++ b).length = 4 * p.length := by
  let r := p ++ p.map Bool.not
  have hr : charge r = 0 := by simp [r, neg_charge]
  refine ⟨p.map Bool.not ++ r.reverse, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact pure_mirror r hr
  · simp [r]; omega

private theorem left_pad (p : PulseWord) :
    ∃ a : PulseWord, Pure (a ++ p) ∧ (a ++ p).length = 4 * p.length := by
  obtain ⟨b, hb, hlen⟩ := right_pad p.reverse
  have hr : Pure (p.reverse ++ b).reverse := by
    rw [PulseWord.Pure, charge_reverse, area_reverse, hb.1, hb.2]
    simp
  refine ⟨b.reverse, by simpa using hr, ?_⟩
  simp only [List.length_append, List.length_reverse] at hlen ⊢
  omega

/-- A bound at the chosen step geometry. There is no uniformity
requirement on K as either the step or the pulse width decreases. -/
def Cap (I : Path → ℝ) (K : ℝ) : Prop :=
  ∀ w : PulseWord, Pure w → |I (pulses w)| ≤ K * (w.length : ℝ) ^ 2

variable {d : Path → Path → ℝ} {I : Path → ℝ} {q : ℝ → ℝ} {h K : ℝ}

private theorem value_bound (hq : OrderedArm q) (hh : 0 < h) (n : ℕ) :
    0 ≤ value q h n ∧ value q h n ≤ (4 * h * q (4 * h)) * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [value]
  have hp : 0 < 4 * h := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := hq.secant hp (show 0 < 4 * h * n by positivity)
    (le_mul_of_one_le_right hp.le hn')
  unfold value
  exact ⟨mul_nonneg (by positivity) (hq.nonneg _ (by positivity)),
    (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)⟩

private theorem horizontal_cut (a : Motion d I q h) (hq : OrderedArm q) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : Cap I K) {p r : PulseWord} {m n : ℕ}
    (hp : Pure p) (hr : Pure r) (hm : p.length = 4 * m) (hn : r.length = 4 * n) :
    d (pulses p) (pulses r) ≤ (4 * h * q (4 * h) + 32 * K) * ((m : ℝ) + n) ^ 2 := by
  have hcut := a.cut_le (p := pulses p) (r := pulses r) (m := m) (n := n)
    (by rw [endpoint_pulses, hm, hp.1, hp.2]; rfl)
    (by rw [endpoint_pulses, hn, hr.1, hr.2]; rfl)
  have h₁ := (abs_le.mp (hc p hp)).1
  have h₂ := (abs_le.mp (hc r hr)).1
  have h₃ := (abs_le.mp (hc (p ++ r)
    (by simp [PulseWord.Pure, area_append, hp.1, hr.1, hp.2, hr.2]))).2
  simp only [List.length_append, pulses_append, hm, hn, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat] at h₁ h₂ h₃
  have hk : 0 ≤ 4 * h * q (4 * h) := mul_nonneg (by positivity) (hq.nonneg _ (by positivity))
  have hmn : (m : ℝ) + n ≤ ((m : ℝ) + n) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (m + n)
  have hcross : 0 ≤ K * m * n := by positivity
  linarith only [hcut, h₁, h₂, h₃, hcross, mul_le_mul_of_nonneg_left hmn hk,
    (value_bound hq hh m).2, (value_bound hq hh n).2, (value_bound hq hh (m+n)).1]

/-- A common quadratic bound for every binary cut, including words
which do not themselves end in a horizontal frame. -/
theorem Motion.padded (a : Motion d I q h) (hq : OrderedArm q) (hh : 0 < h)
    (hK : 0 ≤ K) (hc : Cap I K) (p r : PulseWord) :
    d (pulses p) (pulses r) ≤
      (4 * h * q (4 * h) + 32 * K) * ((p.length : ℝ) + r.length) ^ 2 := by
  obtain ⟨l, hl, hl'⟩ := left_pad p
  obtain ⟨b, hb, hb'⟩ := right_pad r
  exact (a.extend l p r b).trans (horizontal_cut a hq hh hK hc hl hb hl' hb')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
end
