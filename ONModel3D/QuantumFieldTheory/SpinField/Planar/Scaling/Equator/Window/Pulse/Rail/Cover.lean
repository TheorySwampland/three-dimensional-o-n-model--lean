module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Clear
public import UniqueCFT.Geometry.Pulse.Short.Flat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first layer larger than the endpoint depth covers the
displacement of each rail. Both complete chains therefore dominate
the cost of reaching the same pointwise common pair. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Sweep

open UniqueCFT.Geometry.Pulse.Short Real

variable {ε m ρ K L x : ℝ} (b : Sweep ε m ρ K)

include b in
private theorem amplitude (n : ℕ) :
    2 / (2 * ε) * (radius m (n + 1)) ^ 2 + radius m (n + 1) ≤ K * height n := by
  have he := b.fraction
  have hm := b.shoulder
  have hpow : ((2 : ℝ)^n)^2 = 4^n := by rw [pow_right_comm]; norm_num
  have h₁ : 2 / (2 * ε) * (radius m (n + 1)) ^ 2 = 4 * m ^ 2 / ε * 4 ^ n := by
    rw [radius_succ, radius, mul_pow, mul_pow, hpow]
    field_simp
    norm_num
  have h₂ : radius m (n + 1) ≤ 2 * m * 4 ^ n := by
    rw [radius_succ, radius, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ two_pos.le (by norm_num) n)
      (by positivity)
  rw [height, h₁]
  linarith only [h₂, mul_le_mul_of_nonneg_right b.large (show (0 : ℝ) ≤ 4 ^ n by positivity),
    mul_pos (zero_lt_one.trans_le b.positive) (show (0 : ℝ) < 4 ^ n by positivity)]

include b in
theorem cover {g : ℝ → ℝ} (t : Track 2 L ε m g) (n : ℕ) (hx : depth L x ≤ radius m n) :
    |g x| ≤ total L m K n x := by
  induction n with
  | zero =>
    rw [t.stationary x (by simpa [radius] using hx), abs_zero]
    exact b.total_nonneg _ _ _
  | succ n ih =>
    rw [total_succ]
    rcases le_total (depth L x) (radius m n) with h | h
    · exact (ih h).trans (le_add_of_nonneg_right ((b.shift L n).nonneg x))
    have hpos := (b.radius_pos n).le.trans h
    have he := b.fraction
    rw [b.ramp_full n h]
    exact (t.endpoint hpos).trans ((add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hpos hx 2) (by positivity)) hx).trans ((b.amplitude n).trans
        (le_add_of_nonneg_left (b.total_nonneg L n x))))

theorem both {i : Pair L} (t : Tracks i.val ε m) (n : ℕ) (hn : L ≤ radius m n) :
    Drop.run i (b.drop L) n ≤ flat i.val.length ∧
      Drop.run (flat i.val.length) (b.drop L) n ≤ i := by
  have h (x : ℝ) : depth L x ≤ radius m n := by
    rcases le_total x L with hx | hx
    · exact (min_le_left _ _).trans (hx.trans hn)
    exact (min_le_right _ _).trans ((sub_nonpos.mpr hx).trans (b.radius_pos n).le)
  have hu (x : ℝ) := abs_le.mp (b.cover t.top n (h x))
  have hv (x : ℝ) : -total L m K n x ≤ 2 - i.val.k x ∧
      2 - i.val.k x ≤ total L m K n x := abs_le.mp (b.cover t.bottom n (h x))
  let j := flat i.val.length
  have hj (x : ℝ) : j.val.g x = 0 ∧ j.val.k x = 2 := ⟨rfl, rfl⟩
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, ⟨fun x => ?_, fun x => ?_⟩⟩
  · change _ ≤ j.val.g x
    rw [(hj x).1]
    linarith only [(b.run i n x).1, (hu x).2]
  · change j.val.k x ≤ _
    rw [(hj x).2]
    linarith only [(b.run i n x).2, (hv x).2]
  · change (Drop.run j (b.drop L) n).val.g x ≤ _
    linarith only [(b.run j n x).1, (hj x).1, (hu x).1]
  · change _ ≤ (Drop.run j (b.drop L) n).val.k x
    linarith only [(b.run j n x).2, (hj x).2, (hv x).1]

include b in
theorem bound {G : ℝ → ℝ} (a : Ledger G) {i : Pair L} {v : ℝ}
    (hs : a.Signed i (flat i.val.length) v) (t : Tracks i.val ε m)
    (n : ℕ) (hn : L ≤ radius m n) :
    |v| ≤ n * (2 * K * G ρ / ρ * L) := by
  have hf := flatTracks (flat i.val.length) rfl rfl b.fraction b.slow b.shoulder
  obtain ⟨hl, hr⟩ := b.both t n hn
  exact a.abs_le hs
    ((a.mono (le_meet (Drop.run_le _ _ _) hl) (meet_left _ _)).trans (b.price a t n))
    ((a.mono (le_meet hr (Drop.run_le _ _ _)) (meet_right _ _)).trans (b.price a hf n))

private theorem layers {h : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ l : ℕ, ∃ n : ℕ, h * l ≤ radius m n ∧
      (n : ℝ) ≤ C * log (2 + l) := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (h / m) (by norm_num : (1 : ℝ) < 2)
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨((r : ℝ) + 2) / log 2, by positivity, fun l => ?_⟩
  let j := Nat.log 2 (2 + l)
  have h₁ : (2 : ℝ) ^ j ≤ 2 + l := by
    exact_mod_cast Nat.pow_log_le_self 2 (show 2 + l ≠ 0 by omega)
  have h₃ : (2 : ℝ) + l < 2 ^ (j + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 + l)
  refine ⟨r + (j + 1), ?_, ?_⟩
  · rw [radius, pow_add, ← mul_assoc]
    exact mul_le_mul ((div_lt_iff₀' hm).mp hr).le
      ((le_add_of_nonneg_left two_pos.le).trans h₃.le) (by positivity) (by positivity)
  · have hc := log_le_log (by positivity) h₁
    rw [log_pow] at hc
    have hd : log 2 ≤ log (2 + l) := log_le_log two_pos (le_add_of_nonneg_right (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ h₂, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith only [hc, hd, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg r)]

include b in
theorem growth {G : ℝ → ℝ} (a : Ledger G) {h : ℝ} (hh : 0 < h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (l : ℕ) (i : Pair (h * l)) (v : ℝ), a.Signed i (flat i.val.length) v →
      Tracks i.val ε m → |v| ≤ B * (1 + l) * log (2 + l) := by
  obtain ⟨C, hC, hc⟩ := layers (h := h) b.shoulder
  have hK := zero_lt_one.trans_le b.positive
  have hρ := b.width
  have hG := a.positive ρ
  refine ⟨C * (2 * K * G ρ / ρ) * h, by positivity, ?_⟩
  intro l i v hs t
  obtain ⟨n, hn, hn'⟩ := hc l
  refine (b.bound a hs t n hn).trans ?_
  calc
    _ ≤ C * log (2 + l) * (2 * K * G ρ / ρ * (h * (1 + l))) := by
      refine mul_le_mul hn' ?_ (by positivity) ((Nat.cast_nonneg n).trans hn')
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Sweep
