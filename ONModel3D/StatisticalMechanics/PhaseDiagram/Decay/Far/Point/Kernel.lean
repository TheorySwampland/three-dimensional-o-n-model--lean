module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Newton

/-! The test function of the strong prediction at one outer point, arrival/flux.md (1): the
Newton kernel seen from the point minus the multiple of the cutoff with the same value near
the origin. It is small near the origin, and its sum against the inverse cube of the radius
is of the order of the inverse distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Point

open Finset
open Infrared (step)
open Radial (rad lap newton shell)
open Ratio (wave)
open Ratio.Far (half)

variable {n : ℕ} {x y : Site}

/-- The Newton kernel at `y` minus a cutoff. -/
def tilt (n : ℕ) (y x : Site) : ℝ := newton (x - y) - 2 * newton y * half n x

theorem lap_tilt (n : ℕ) (y x : Site) :
    lap (tilt n y) x = lap newton (x - y) - 2 * newton y * wave n x := by
  rw [Ratio.Far.wave_apply, ← Ratio.Far.lap_shift newton y x]
  simp only [lap, tilt, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem tilt_near (h1 : 2 * rad x ≤ rad y) (h2 : 2 * rad x ≤ 2 ^ n) :
    |tilt n y x| ≤ 384 * rad x / (1 + rad y : ℝ) ^ 2 := by
  have h := Radial.path_decay (f := newton) (C := 32) (by norm_num) Radial.newton_add_step
    (y := -y) (z := x) (by rwa [Radial.rad_neg])
  rw [neg_add_eq_sub, Radial.newton_neg, Radial.rad_neg] at h
  rw [tilt, Ratio.Far.half_one h2, show 2 * newton y * (1 / 2) = newton y by ring]
  exact h.trans_eq (by ring)

theorem tilt_out (h : 2 ^ (n + 1) ≤ rad x) : tilt n y x = newton (x - y) := by
  rw [tilt, Ratio.Far.half_far h, mul_zero, sub_zero]

theorem tilt_le (n : ℕ) (y x : Site) :
    |tilt n y x| ≤ 2 / (1 + rad (x - y) : ℝ) + 2 / (1 + rad y : ℝ) := by
  have h1 := Radial.newton_le (x - y)
  have h2 := Radial.newton_le y
  have h3 := (Radial.newton_pos (x - y)).le
  have h4 := (Radial.newton_pos y).le
  have h5 := Ratio.Far.half_nonneg n x
  have h6 := Ratio.Far.half_le n x
  have h7 : 2 * newton y * half n x ≤ newton y := by nlinarith
  have h8 : 0 ≤ 2 * newton y * half n x := by positivity
  rw [tilt, abs_le]
  constructor <;> linarith

/-- The bound of the shells. -/
def share (n k : ℕ) : ℝ := if k ≤ n then 2 ^ k / 4 ^ n else 1 / 2 ^ k

theorem share_sum (n : ℕ) : Summable (share n) ∧ ∑' k, share n k ≤ 3 / 2 ^ n := by
  have h1 : (fun k => share n (k + (n + 1))) = fun k => (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) ^ k := by
    funext k
    rw [share, ite_eq_right (by omega), ← pow_add, one_div_pow, add_comm k]
  have h2 : Summable fun k => share n (k + (n + 1)) := by
    rw [h1]
    exact summable_geometric_two.mul_left _
  have h3 := (summable_nat_add_iff (n + 1)).mp h2
  refine ⟨h3, ?_⟩
  rw [← h3.sum_add_tsum_nat_add (n + 1), h1, tsum_mul_left, tsum_geometric_two]
  have h4 : ∑ k ∈ range (n + 1), share n k = (2 ^ (n + 1) - 1) / 4 ^ n := by
    have h5 : ∑ k ∈ range (n + 1), share n k = (∑ k ∈ range (n + 1), (2 : ℝ) ^ k) / 4 ^ n := by
      rw [sum_div]
      exact sum_congr rfl fun k hk => by
        rw [share, ite_eq_left (by have := mem_range.mp hk; omega)]
    rw [h5, geom_sum_eq (by norm_num)]
    norm_num
  have h6 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h7 : (0 : ℝ) < 2 ^ n := by positivity
  have h8 : ((2 : ℝ) ^ (n + 1) - 1) / 4 ^ n ≤ 2 / 2 ^ n := by
    rw [h6, div_le_div_iff₀ (by positivity) h7, pow_succ]
    nlinarith
  have h9 : (1 / 2 : ℝ) ^ (n + 1) * 2 = 1 / 2 ^ n := by
    rw [pow_succ, one_div_pow]
    ring
  rw [h4, h9]
  calc _ ≤ (2 : ℝ) / 2 ^ n + 1 / 2 ^ n := add_le_add_left h8 _
    _ = _ := by ring

/-- One shell of the test function against the inverse cube. -/
theorem tilt_shell {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hy : a * 2 ^ n ≤ rad y) (k : ℕ) :
    ∑ x ∈ shell k, |tilt n y x| / (rad x : ℝ) ^ 3 ≤ 48000 / a ^ 2 * share n k := by
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have h8 : (8 : ℝ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k := by rw [← mul_pow, ← mul_pow]; norm_num
  have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  have hY : 0 < (rad y : ℝ) := lt_of_lt_of_le (by positivity) hy
  have hcard := Radial.card_shell k
  have hx (x : Site) (hx : x ∈ shell k) : (2 : ℝ) ^ k ≤ rad x := by
    exact_mod_cast (Radial.mem_shell.mp hx).1
  by_cases hc : (4 : ℝ) * 2 ^ k ≤ a * 2 ^ n
  · have hkn : k ≤ n := by
      by_contra h
      have h1 : (2 : ℝ) ^ n ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
      nlinarith
    have hp (x : Site) (hs : x ∈ shell k) :
        |tilt n y x| / (rad x : ℝ) ^ 3 ≤ 384 / ((a * 2 ^ n) ^ 2 * 4 ^ k) := by
      have h1 := hx x hs
      have h2 : (rad x : ℝ) ≤ 2 * 2 ^ k := by
        have := (Radial.mem_shell.mp hs).2.le
        rw [pow_succ, mul_comm] at this
        exact_mod_cast this
      have h0 : 0 < (rad x : ℝ) := ht.trans_le h1
      have h5 : 2 * rad x ≤ rad y := by
        have : (2 : ℝ) * rad x ≤ rad y := by linarith
        exact_mod_cast this
      have h6 : 2 * rad x ≤ 2 ^ n := by
        have : (2 : ℝ) * rad x ≤ 2 ^ n := by nlinarith
        exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      refine (tilt_near h5 h6).trans ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 : (a * 2 ^ n) ^ 2 ≤ (1 + rad y : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h9 : (4 : ℝ) ^ k ≤ rad x ^ 2 := by rw [h4k, sq]; exact mul_self_le_mul_self ht.le h1
      calc 384 * (rad x : ℝ) * ((a * 2 ^ n) ^ 2 * 4 ^ k)
          ≤ 384 * (rad x : ℝ) * ((1 + rad y : ℝ) ^ 2 * rad x ^ 2) := by gcongr
        _ = _ := by ring
    refine (sum_le_card_nsmul _ _ _ hp).trans ?_
    rw [nsmul_eq_mul, share, ite_eq_left hkn]
    calc _ ≤ 125 * (8 : ℝ) ^ k * (384 / ((a * 2 ^ n) ^ 2 * 4 ^ k)) := by gcongr
      _ = _ := by rw [h8, h4, h4k]; field_simp; norm_num
  · rw [not_le] at hc
    have hs1 : ∑ x ∈ shell k, 1 / (1 + rad (x - y) : ℝ) ≤ 250 * 4 ^ k := Radial.inverse_shift hcard y
    by_cases hkn : k ≤ n
    · have hp (x : Site) (hs : x ∈ shell k) : |tilt n y x| / (rad x : ℝ) ^ 3 ≤
          2 / 8 ^ k * (1 / (1 + rad (x - y) : ℝ)) + 2 / (a * 2 ^ n * 8 ^ k) := by
        have h1 := hx x hs
        have h3 : (8 : ℝ) ^ k ≤ rad x ^ 3 := by
          rw [show (8 : ℝ) ^ k = (2 ^ k) ^ 3 by rw [h8]; ring]
          exact pow_le_pow_left₀ ht.le h1 3
        have h5 : (2 : ℝ) / (1 + rad y) ≤ 2 / (a * 2 ^ n) := by gcongr; linarith
        calc _ ≤ (2 / (1 + rad (x - y) : ℝ) + 2 / (a * 2 ^ n)) / 8 ^ k := by
              gcongr
              exact (tilt_le n y x).trans (by linarith)
          _ = _ := by field_simp
      refine (sum_le_sum hp).trans ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, share, ite_eq_left hkn]
      have e1 : 2 / (8 : ℝ) ^ k * ∑ x ∈ shell k, 1 / (1 + rad (x - y) : ℝ) ≤
          2 / 8 ^ k * (250 * 4 ^ k) := by gcongr
      have e2 : ((shell k).card : ℝ) * (2 / (a * 2 ^ n * 8 ^ k)) ≤
          125 * 8 ^ k * (2 / (a * 2 ^ n * 8 ^ k)) := by gcongr
      have e3 : 2 / (8 : ℝ) ^ k * (250 * 4 ^ k) = 500 / 2 ^ k := by
        rw [h8, h4k]; field_simp; norm_num
      have e4 : 125 * (8 : ℝ) ^ k * (2 / (a * 2 ^ n * 8 ^ k)) = 250 / (a * 2 ^ n) := by
        field_simp; norm_num
      have e5 : 500 / (2 : ℝ) ^ k ≤ 8000 * 2 ^ k / (a * 2 ^ n) ^ 2 := by
        rw [div_le_div_iff₀ ht (by positivity)]
        have : (a * 2 ^ n) ^ 2 ≤ (4 * 2 ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hc.le 2
        nlinarith
      have e6 : 250 / (a * (2 : ℝ) ^ n) ≤ 1000 * 2 ^ k / (a * 2 ^ n) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < a * (2 : ℝ) ^ n := by positivity
        nlinarith
      have e7 : 48000 / a ^ 2 * ((2 : ℝ) ^ k / 4 ^ n) =
          8000 * 2 ^ k / (a * 2 ^ n) ^ 2 + 40000 * 2 ^ k / (a * 2 ^ n) ^ 2 := by
        rw [h4]; field_simp; norm_num
      have e8 : 1000 * (2 : ℝ) ^ k / (a * 2 ^ n) ^ 2 ≤ 40000 * 2 ^ k / (a * 2 ^ n) ^ 2 := by
        gcongr; norm_num
      rw [e7]
      linarith
    · have hp (x : Site) (hs : x ∈ shell k) : |tilt n y x| / (rad x : ℝ) ^ 3 ≤
          2 / 8 ^ k * (1 / (1 + rad (x - y) : ℝ)) := by
        have h1 := hx x hs
        have h3 : (8 : ℝ) ^ k ≤ rad x ^ 3 := by
          rw [show (8 : ℝ) ^ k = (2 ^ k) ^ 3 by rw [h8]; ring]
          exact pow_le_pow_left₀ ht.le h1 3
        have h5 : 2 ^ (n + 1) ≤ rad x :=
          (Nat.pow_le_pow_right two_pos (by omega)).trans (Radial.mem_shell.mp hs).1
        rw [tilt_out h5, abs_of_pos (Radial.newton_pos _)]
        calc _ ≤ (2 / (1 + rad (x - y) : ℝ)) / 8 ^ k := by
              gcongr
              exact Radial.newton_le _
          _ = _ := by field_simp
      refine (sum_le_sum hp).trans ?_
      rw [← mul_sum, share, ite_eq_right hkn]
      calc _ ≤ 2 / (8 : ℝ) ^ k * (250 * 4 ^ k) := by gcongr
        _ = 500 * (1 / 2 ^ k) := by rw [h8, h4k]; field_simp; norm_num
        _ ≤ _ := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          have : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
          linarith

/-- The test function against the inverse cube. -/
theorem tilt_sum {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hy : a * 2 ^ n ≤ rad y) (S : Finset Site) :
    ∑ x ∈ S, |tilt n y x| / (rad x : ℝ) ^ 3 ≤ 144000 / (a ^ 2 * 2 ^ n) := by
  obtain ⟨h1, h2⟩ := share_sum n
  obtain ⟨h3, h4⟩ := Radial.shell_sum (f := fun x => |tilt n y x| / (rad x : ℝ) ^ 3)
    (fun x => by positivity) (by simp) (h1.mul_left (48000 / a ^ 2)) (tilt_shell ha ha1 hy)
  refine (h3.sum_le_tsum S fun x _ => by positivity).trans (h4.trans ?_)
  rw [tsum_mul_left]
  calc _ ≤ 48000 / a ^ 2 * (3 / 2 ^ n) := by gcongr
    _ = _ := by field_simp; norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Point
end
