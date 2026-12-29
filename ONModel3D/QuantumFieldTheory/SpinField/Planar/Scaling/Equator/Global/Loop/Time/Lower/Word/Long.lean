module

public import UniqueCFT.Entropy.WordMerge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Long pulse comparison with only an inequality for straight cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Word

open UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path

variable {d : Path → Path → ℝ} {I : Path → ℝ} {e : ℝ → ℝ} {h b : ℝ}

/-- Only an upper estimate is required on the physical straight contact. -/
def Cuts (d : Path → Path → ℝ) (e : ℝ → ℝ) (h : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → d [.flat] (flats m) ≤
    e (4*h) + e (4*m*h) - e (4*((m:ℝ)+1)*h)

/-- The test word may repeat the same long block any number of times. -/
def Cap (I : Path → ℝ) (h b : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ (n : ℕ) (w : UniqueCFT.Entropy.PulseWord),
    0 < n ∧ w.reverse = w ∧ charge w = 0 ∧ w.length = 4*n ∧
    I (pulses w) ≤ 4*n*h * (b + δ)

private theorem total (hd : MergeLaw d) (hc : Cuts d e h) (m : ℕ) (hm : 0 < m) :
    cost d (flats m) + e (4*m*h) ≤ m * e (4*h) := by
  induction m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · change cost d [.flat] + e (4*(((0:ℕ)+1:ℕ):ℝ)*h) ≤ _
      simp [hd.cost_singleton]
    rw [flats_succ, hd.cost_append, hd.cost_singleton, Nat.cast_succ]
    linarith only [ih hm,hc m hm]

private theorem select (hd : MergeLaw d) (hl : Local (net d I))
    (hg : Growth (net d I ∘ pulses)) (hz : ∀ m, I (flats m) = 0)
    (hc : Cuts d e h) (hh : 0 < h) (he : ∀ u > (0:ℝ), 0 ≤ e u)
    (hn : Cap I h b) (δ : ℝ) (hδ : 0 < δ) :
    0 ≤ e (4*h) / (4*h) + net d I (pulses period) / (4*h) + b + δ := by
  obtain ⟨n,w,hpos,hw,hb,hw',hi⟩ := hn δ hδ
  have hJ : net d I (pulses w) = net d I (pulses (longBlock n)) :=
    Locality.palindrome_eq hl.locality hg hw (reverse_longBlock n) hb (charge_longBlock n)
      (hw'.trans (length_longBlock n).symm)
  rw [hl.longBlock hg] at hJ
  have hz' : I [.flat] = 0 := hz 1
  unfold net at hJ
  rw [hz,hd.cost_singleton,hz'] at hJ
  have ht := total hd hc n hpos
  have h₀ := hd.cost_nonneg (pulses w)
  have ht' := he (4*n*h) (by positivity)
  unfold net
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  linarith only [ht,h₀,ht',hi,hJ]

theorem compare (hd : MergeLaw d) (hl : Local (net d I))
    (hg : Growth (net d I ∘ pulses)) (hz : ∀ m, I (flats m) = 0)
    (hc : Cuts d e h) (hh : 0 < h) (he : ∀ u > (0:ℝ), 0 ≤ e u)
    (hn : Cap I h b) :
    0 ≤ e (4*h) / (4*h) + net d I (pulses period) / (4*h) + b :=
  le_of_forall_pos_le_add (select hd hl hg hz hc hh he hn)

end Word

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
