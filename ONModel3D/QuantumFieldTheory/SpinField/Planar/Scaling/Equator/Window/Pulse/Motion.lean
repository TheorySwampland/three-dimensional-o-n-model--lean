module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Straight cuts need only an upper bound by the corresponding
finite-arm cost. Locality transfers this inequality to every horizontal
pair and gives a telescoping bound along the full straight word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

/-- The arm associated with n straight segments has length 4hn. -/
def value (q : ℝ → ℝ) (h : ℝ) (n : ℕ) : ℝ := 4 * h * n * q (4 * h * n)

/-- A motion table on one fixed pulse geometry. The extension
inequality is required only for binary paths. -/
structure Motion (d : Path → Path → ℝ) (I : Path → ℝ) (q : ℝ → ℝ) (h : ℝ) : Prop where
  merge : MergeLaw d
  change : LocalSteps (net d I)
  flat : ∀ m, I (flats m) = 0
  extend : ∀ a p r b : PulseWord, d (pulses p) (pulses r) ≤
    d (pulses (a ++ p)) (pulses (r ++ b))
  straight : ∀ m n : ℕ, 0 < m → 0 < n →
    d (flats m) (flats n) ≤ value q h m + value q h n - value q h (m + n)

variable {d : Path → Path → ℝ} {I : Path → ℝ} {q : ℝ → ℝ} {h : ℝ}

namespace Motion

private theorem cut (a : Motion d I q h) (m n : ℕ) :
    d (flats m) (flats n) ≤ value q h m + value q h n - value q h (m + n) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [value, show flats 0 = [] from rfl, a.merge.nil_left]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [value, show flats 0 = [] from rfl, a.merge.nil_right]
  exact a.straight m n hm hn

theorem flat_cost (a : Motion d I q h) (n : ℕ) :
    cost d (flats n) ≤ n * value q h 1 - value q h n := by
  induction n with
  | zero => simp [flats, cost, value]
  | succ n ih =>
    have hcut := a.cut 1 n
    rw [Nat.add_comm 1 n, show flats 1 = [.flat] from rfl] at hcut
    rw [flats_succ, a.merge.cost_append, a.merge.cost_singleton, Nat.cast_succ]
    linarith only [ih, hcut]

theorem flat_le (a : Motion d I q h) (hq : ∀ x : ℝ, 0 < x → 0 ≤ q x) (hh : 0 < h)
    (n : ℕ) : cost d (flats n) ≤ n * (4 * h * q (4 * h)) := by
  have hval : 0 ≤ value q h n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [value]
    exact mul_nonneg (by positivity) (hq _ (by positivity))
  simpa only [value, Nat.cast_one, mul_one] using
    (a.flat_cost n).trans (sub_le_self _ hval)

/-- Transfer the straight cut upper bound to arbitrary horizontal
paths. Only the three changes in the signed correction remain. -/
theorem cut_le (a : Motion d I q h) {p r : Path} {m n : ℕ}
    (hp : endpoint p = horizontal (4 * m)) (hr : endpoint r = horizontal (4 * n)) :
    d p r ≤ value q h m + value q h n - value q h (m + n) + I (p ++ r) - I p - I r := by
  have hl : Path.Local (net d I) := a.change.full
  have h₁ := hl (hp.trans (endpoint_flats m).symm) [] r [] []
    (by simpa only [List.nil_append] using
      (show Straight p from ⟨_, hp⟩).append (show Straight r from ⟨_, hr⟩))
    (by simpa using (show Straight p from ⟨_, hp⟩))
  have h₂ := hl (hr.trans (endpoint_flats n).symm) (flats m) [] [] []
    (by simpa using (straight_flats m).append (show Straight r from ⟨_, hr⟩))
    (by simpa using (show Straight r from ⟨_, hr⟩))
  have hf : I (flats m ++ flats n) = 0 := by
    unfold flats
    rw [List.replicate_append_replicate]
    exact a.flat _
  simp only [List.nil_append, List.append_nil, net, a.merge.cost_append, a.flat, hf] at h₁ h₂
  linarith only [h₁, h₂, a.cut m n]

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
end
