module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At any point changed in a noninitial stage, the previous ramp is
full on the whole neighborhood used to test separation. Its height
alone pays for the new gap. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Pulse.Short

namespace Sweep

variable {ε m ρ K L x : ℝ} (b : Sweep ε m ρ K)

include b in
private theorem shield (n : ℕ) {y : ℝ}
    (hx : 3 * radius m n / 4 ≤ depth L x) (hy : |y - x| ≤ 2 * (ρ / ε)) :
    height n / 128 ≤ 7 * 2 / 8 + total L m K n y := by
  have hm : 2 * (ρ / ε) ≤ m / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ b.fraction]
    linarith only [b.offset]
  cases n with
  | zero =>
    norm_num [height, total]
  | succ n =>
    rw [radius_succ] at hx
    have hd := depth_sub L x y
    rw [abs_sub_comm] at hd
    have hs : radius m n ≤ depth L y := by
      linarith only [hx, hd, hy, hm, b.base n, b.shoulder]
    rw [height_succ, total_succ, b.ramp_full n hs]
    linarith only [b.total_nonneg L n y, height_pos n,
      le_mul_of_one_le_left (height_pos n).le b.positive]

include b in
theorem room {i j : Rails 2 L} (t : Tracks i ε m) (n : ℕ) (hji : j ≤ i)
    (hu : ∀ y, i.g y - j.g y = total L m K n y)
    (hx : 3 * radius m n / 4 ≤ depth L x) :
    Room j 128 ρ (height n) x := by
  have hh : 2 ≤ height n :=
    le_mul_of_one_le_right two_pos.le (one_le_pow₀ (by norm_num))
  have he := b.fraction
  have hp := b.width
  have hp' := b.narrow.trans b.slow
  have hn : ρ ^ 2 ≤ 2 * ε * height n := by
    refine (pow_two ρ).le.trans ((mul_le_of_le_one_right hp.le hp').trans ?_)
    linarith only [b.narrow, le_mul_of_one_le_right he.le (one_le_two.trans hh), he]
  have hdepth : ρ ≤ depth L x := by
    linarith only [b.offset, mul_le_of_le_one_right b.shoulder.le b.slow, b.base n,
      hx, b.shoulder]
  refine t.room hp (hp'.trans (one_le_two.trans hh)) hn hdepth ?_ ?_
  · intro y z
    rw [hu, hu]
    exact b.total_lip L n y z
  intro p q hpq
  have hy := (t.top.distance p (t.top.coord.symm x)).2.trans
    (mul_le_mul_of_nonneg_left hpq two_pos.le)
  rw [OrderIso.apply_symm_apply] at hy
  have hf := b.shield n hx hy
  rw [← hu] at hf
  linarith only [hf, hji.2 (t.bottom.coord q), t.gap p q,
    mul_nonneg he.le (sq_nonneg (p - q))]

theorem clearance {i : Pair L} (t : Tracks i.val ε m) (n : ℕ) :
    Clearance (Drop.run i (b.drop L) (n + 1)) (Drop.run i (b.drop L) n) ρ (height n) := by
  have hd (x : ℝ) (hx : x ∈ tsupport (ramp L m K n)) : 3 * radius m n / 4 ≤ depth L x :=
    support_depth (fun _ => b.ramp_zero n) hx
  rw [Drop.run]
  refine ⟨Drop.le _ _, ?_, ?_⟩
  · rw [Drop.upper_diff]
    exact fun x hx => b.room t n (Drop.run_le i (b.drop L) n)
      (fun y => (b.run i n y).1) (hd x hx)
  · rw [Drop.lower_diff]
    intro x hx
    apply b.room t.swap n (Rails.swap_mono (Drop.run_le i (b.drop L) n)) _ (hd x hx)
    intro y
    rw [Rails.swap_g, Rails.swap_g, Layer.lower, Layer.lower, sub_sub_sub_cancel_left]
    exact (b.run i n y).2

theorem price {G : ℝ → ℝ} (a : Ledger G) {i : Pair L} (t : Tracks i.val ε m) (n : ℕ) :
    a.cost (Drop.run i (b.drop L) n) i ≤ n * (2 * K * G ρ / ρ * L) := by
  rw [a.sum]
  refine (Finset.sum_le_sum (g := fun _ => 2 * K * G ρ / ρ * L) fun j _ => ?_).trans_eq
    (by simp)
  have harea : area (Drop.run i (b.drop L) (j + 1)) (Drop.run i (b.drop L) j) ≤
      2 * (L * (K * height j)) := by
    rw [Drop.run]
    apply area_le
    · intro x _
      rw [Drop.upper_growth, sub_sub_cancel]
      exact b.ramp_bound L j x
    · intro x _
      rw [Drop.lower_growth, add_sub_cancel_left]
      exact b.ramp_bound L j x
  refine (a.step b.width (height_pos j) b.dyadic (b.clearance t j) harea).trans_eq ?_
  have hρ := b.width
  have hh := height_pos j
  field_simp

end Sweep

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
