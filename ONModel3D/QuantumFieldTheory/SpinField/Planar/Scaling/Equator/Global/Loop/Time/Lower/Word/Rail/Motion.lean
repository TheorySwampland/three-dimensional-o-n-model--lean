module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Word.Rail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite straight cuts and a table at fixed speed provide growth
without imposing any uniform bound on the transverse arm prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word

open Real Set
open Window.Pulse
open Window.Pulse.Rail
open UniqueCFT.Entropy.PulseWord UniqueCFT.Entropy.PulseWord.Path

variable {d : Path → Path → ℝ} {I : Path → ℝ} {e G : ℝ → ℝ} {h ε : ℝ}

/-- At positive lengths the motion value is the measured straight cost. -/
theorem motion (hd : MergeLaw d) (hlocal : LocalSteps (net d I))
    (hflat : ∀ m, I (flats m) = 0)
    (hext : ∀ u p q v : Path, d p q ≤ d (u ++ p) (q ++ v))
    (hcuts : ∀ m n : ℕ, 0 < m → 0 < n → d (flats m) (flats n) ≤
      e (4*h*m) + e (4*h*n) - e (4*h*m+4*h*n)) (hh : 0 < h) :
    Motion d I (fun v => e v / v) h := by
  refine ⟨hd,hlocal,hflat,?_,?_⟩
  · intro u p q v
    rw [pulses_append,pulses_append]
    exact hext _ _ _ _
  intro m n hm hn
  have hv (i : ℕ) (hi : 0 < i) : value (fun v => e v / v) h i = e (4*h*i) :=
    mul_div_cancel₀ _ (by positivity)
  rw [hv m hm,hv n hn,hv (m+n) (by positivity),Nat.cast_add,mul_add]
  exact hcuts m n hm hn

theorem growth {a : Ledger G} (hh : 0 < h) (hε : ε ∈ Ioo (0:ℝ) (1/8))
    (hq : OrderedArm (fun v => e v / v)) (ha : Motion d I (fun v => e v / v) h)
    (hf : a.Original (speed hh hε.1 (quarter hε)) I) :
    Growth (net d I ∘ pulses) := by
  obtain ⟨B,hB,hb⟩ := Ledger.growth (hf.profiles hε.1 (quarter hε)) hh hε.1 (quarter hε)
  apply ha.growth hq hh (show 0 ≤ 4*B by positivity)
  intro w hw
  rcases w.length.eq_zero_or_pos with hn | hn
  · obtain rfl := List.length_eq_zero_iff.mp hn
    rw [show I (pulses []) = 0 from ha.flat 0]
    simp
  have h₁ : (1:ℝ) + w.length ≤ 2 * w.length := by
    linarith only [show (1:ℝ) ≤ w.length by exact_mod_cast hn]
  have hl : log (2 + w.length : ℝ) ≤ 1 + w.length := by
    linarith only [log_le_sub_one_of_pos (show 0 < (2 + w.length : ℝ) by positivity)]
  refine (hb w hw).trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h₁ 2) hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Word
end
