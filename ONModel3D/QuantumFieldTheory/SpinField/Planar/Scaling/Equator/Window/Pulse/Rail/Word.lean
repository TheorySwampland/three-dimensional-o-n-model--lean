module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Cover
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For short words the original parameterization gives a height
bound with no inverse power of the speed margin. Combine these moves,
the fixed-width sweeps, and the periodically extended profiles on one
ordered cost family. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse.Short UniqueCFT.Entropy UniqueCFT.Entropy.PulseWord
open UniqueCFT.Entropy.PulseWord.Path Real Set

variable {G : ℝ → ℝ} {I : Path → ℝ} {ε η m L h z C K : ℝ} {g : ℝ → ℝ}

/-- On the opposite track the signs of both b and c are reversed. -/
def Parametric {a : ℝ} (t : Track a L η m g) : Prop :=
  ∃ b c : ℝ → ℝ, c 0 = 0 ∧ ∀ p ∈ Icc 0 L,
    |b p| ≤ p ∧ HasDerivAt c (2 * b p) p ∧ g (t.coord p) = c p + b p ^ 2

theorem Parametric.bound {d : ℝ} {t : Track d L η m g} (a : Parametric t) (x : ℝ) (hx : x ∈ Ioo 0 L) :
    |g x| ≤ 3 * L ^ 2 := by
  obtain ⟨b, c, hc, hp⟩ := a
  let p := t.coord.symm x
  have he : t.coord p = x := t.coord.apply_symm_apply x
  have hp₀ : 0 < p := t.coord.lt_iff_lt.mp (by rw [t.start, he]; exact hx.1)
  have hpL : p ≤ L := t.coord.le_iff_le.mp (by rw [t.finish, he]; exact hx.2.le)
  have hd (y : ℝ) (hy : y ∈ Icc 0 p) := hp y ⟨hy.1, hy.2.trans hpL⟩
  obtain ⟨y, hy, hy'⟩ := exists_deriv_eq_slope c hp₀
    (fun u hu => (hd u hu).2.1.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (Ioo_subset_Icc_self hu)).2.1.differentiableAt.differentiableWithinAt)
  have hby := hd y (Ioo_subset_Icc_self hy)
  rw [hby.2.1.deriv, hc, sub_zero, sub_zero, eq_div_iff hp₀.ne'] at hy'
  obtain ⟨hbp, _, hg⟩ := hp p ⟨hp₀.le, hpL⟩
  rw [he] at hg
  rw [hg, ← hy']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hp₀, abs_of_nonneg (sq_nonneg (b p))]
  have hb : 2 * |b y| * p ≤ 2 * L * L :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hby.1.trans (hy.2.le.trans hpL)) two_pos.le)
      hpL hp₀.le (mul_nonneg two_pos.le (hp₀.le.trans hpL))
  have hs := pow_le_pow_left₀ (abs_nonneg _) (hbp.trans hpL) 2
  rw [sq_abs] at hs
  linarith only [hb, hs]

namespace Ledger

variable (a : Ledger G)

/-- One physical comparison for each pure word. Only words of length
at most eight need an explicit height parameterization here. -/
def Profiles (I : Path → ℝ) (h ε : ℝ) : Prop :=
  ∀ w : PulseWord, Pure w → ∃ i : Pair (h * w.length),
    ∃ t : Tracks i.val (ε / (2 - ε)) (ε * h / 4),
      a.Signed i (flat i.val.length) (I (pulses w)) ∧
      (w.length ≤ 8 → Parametric t.top ∧ Parametric t.bottom)

variable {a} (f : a.Profiles I h ε)

private theorem fraction (hε : 0 < ε) (he : ε < 1 / 4) :
    0 < ε / (2 - ε) ∧ ε / (2 - ε) ≤ 1 :=
  ⟨div_pos hε (by linarith), (div_le_one (by linarith : 0 < 2 - ε)).mpr (by linarith)⟩

include f in
theorem growth (hh : 0 < h) (hε : 0 < ε) (he : ε < 1 / 4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w : PulseWord, Pure w →
      |I (pulses w)| ≤ B * (1 + w.length : ℝ) * log (2 + w.length) := by
  obtain ⟨hη, hη'⟩ := fraction hε he
  obtain ⟨ρ, A, b⟩ := Sweep.choose hη hη' (show 0 < ε * h / 4 by positivity)
  obtain ⟨B, hB, hb⟩ := b.growth a hh
  refine ⟨B, hB, fun w hw => ?_⟩
  obtain ⟨i, t, hs, _⟩ := f w hw
  exact hb _ i _ hs t

include f in
theorem small_word (hh : 0 < h) (hε : 0 < ε) (he : ε < 1 / 4) (hC : 1536 ≤ C)
    (w : PulseWord) (hw : Pure w) (hl : w.length ≤ 8)
    (r : ℤ) (hr : 2 * (2 : ℝ) ^ r ≤ ε * h / 16)
    (hr' : 2 * (2 : ℝ) ^ r ≤ 2 * √(ε / (2 - ε))) :
    |I (pulses w)| ≤ C * h ^ 3 * G (2 * 2 ^ r) / (2 * 2 ^ r) := by
  obtain ⟨i, t, hs, ha⟩ := f w hw
  obtain ⟨ht, hb⟩ := ha hl
  obtain ⟨hη, hη'⟩ := fraction hε he
  let ρ := 2 * (2 : ℝ) ^ r
  let L := h * w.length
  have hp : 0 < ρ := by unfold ρ; positivity
  have hd : ρ ≤ 2 := hr'.trans (by
    simpa using mul_le_mul_of_nonneg_left (sqrt_le_sqrt hη') two_pos.le)
  have hn : ρ ^ 2 ≤ 2 * (ε / (2 - ε)) * 2 := by
    refine (pow_le_pow_left₀ hp.le hr' 2).trans_eq ?_
    rw [mul_pow, sq_sqrt hη.le]
    ring
  have hm : ρ ≤ ε * h / 4 := by
    unfold ρ
    linarith only [hr, mul_pos hε hh]
  have hf := flatTracks (flat i.val.length) rfl rfl hη hη' (show 0 < ε * h / 4 by positivity)
  have hs' (x : ℝ) (hx : x ∈ Ioo 0 L) :
      |i.val.g x - (flat i.val.length).val.g x| ≤ 3 * L ^ 2 ∧
      |i.val.k x - (flat i.val.length).val.k x| ≤ 3 * L ^ 2 := by
    change |i.val.g x - 0| ≤ _ ∧ |i.val.k x - 2| ≤ _
    rw [sub_zero, abs_sub_comm (i.val.k x)]
    exact ⟨ht.bound x hx, hb.bound x hx⟩
  refine (a.small hs t hf hp ⟨r, rfl⟩ hd hn hm (by positivity) hs').trans ?_
  have hL : L ≤ 8 * h := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hh.le
  have hc : 3 * L ^ 3 ≤ C * h ^ 3 := by
    linarith only [pow_le_pow_left₀ i.val.length hL 3,
      mul_le_mul_of_nonneg_right hC (show 0 ≤ h ^ 3 by positivity)]
  calc
    _ = 3 * L ^ 3 * G ρ / ρ := by unfold L; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (a.positive _)) hp.le

include f in
theorem expense (hh : 0 < h) (hε : 0 < ε) (he : ε < 1 / 4) (hC : 1536 ≤ C)
    (hg : ∀ r : ℤ, G (2 * 2 ^ r) ≤ K) (hl : a.Line z) (hp : a.Periods I h ε C) :
    Expense I G z h ε C K := by
  refine ⟨hg, growth f hh hε he, ?_, a.retreat hl hp⟩
  intro r hr hr'
  constructor <;> apply small_word f hh hε he hC _ _ _ r hr hr' <;>
    first | decide | (unfold PulseWord.Pure; decide)

end Ledger

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
