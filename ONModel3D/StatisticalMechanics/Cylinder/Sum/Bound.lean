module

public import ONModel3D.StatisticalMechanics.Cylinder.Sum.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Power
import Mathlib.Tactic

/-! On the low frequencies the spectral error is smaller than the
inverse square of the frequency height. At greater heights the weak
power of the width costs at most the square root of the height.
This gives one summable bound for all spatial labels. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum

open Filter Shape Real
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m δ a C : ℝ} {M : ℕ} {p : Frequency}

private theorem int_zero {z : ℤ} (h : |(z : ℝ)| < 1) : z = 0 := by
  have h' : |z| < (1 : ℤ) := by exact_mod_cast h
  obtain ⟨hl,hu⟩ := abs_lt.mp h'
  omega

theorem height_wave (hM : 0 < M) (hp : p ≠ 0) : height p ≤ M * √(wave M p) := by
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hj := wave_time hM p
  have hk (i : Fin 2) := (wave_space M p i).trans
    (le_mul_of_one_le_left (sqrt_nonneg _) hm)
  refine max_le ?_ (max_le hj (max_le (hk 0) (hk 1)))
  by_contra! h
  exact hp (Prod.ext (int_zero (hj.trans_lt h))
    (funext fun i => int_zero ((hk i).trans_lt h)))

theorem wave_pos (hM : 0 < M) (hp : p ≠ 0) : 0 < wave M p :=
  sqrt_pos.mp (pos_of_mul_pos_right ((height_pos p).trans_le (height_wave hM hp))
    (Nat.cast_nonneg _))

private theorem target_bound {t : ℝ} (hM : 0 < M) (hp : p ≠ 0) (ht : 0 < t) (i : Fin N) :
    |Shape.target M t i p| ≤ (M:ℝ)^2 / height p ^ 2 := by
  have hh := pow_le_pow_left₀ (height_pos _).le (height_wave hM hp) 2
  rw [mul_pow,Real.sq_sqrt (wave_nonneg _ _)] at hh
  refine (target_le M ht i p).trans ?_
  rw [propagator,div_le_div_iff₀ (add_pos (wave_pos hM hp) ht) (pow_pos (height_pos _) _),one_mul]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.le) (sq_nonneg _))

private theorem large {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : 0 < δ) (hu : δ < a/16) (h : x^a ≤ y^2) : x^δ ≤ √y := by
  have hx' := zero_lt_one.trans_le hx
  have hy' := zero_lt_one.trans_le hy
  refine (Real.rpow_le_rpow_of_exponent_le hx (by linarith : δ ≤ a * (1/4))).trans ?_
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hx'.le _) h (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_mul hx'.le, ← Real.rpow_natCast y 2,
    ← Real.rpow_mul hy'.le, show ((2:ℕ):ℝ)*(1/4) = 1/2 by norm_num, ← Real.sqrt_eq_rpow] at he
  exact he

theorem lower_mem (hd : 0 < δ) (L : ℕ+) :
    lower δ L ∈ Set.Icc (lower δ L) (2 * upper δ L) := by
  have hL : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  exact ⟨le_rfl,(Real.rpow_le_rpow_of_exponent_le hL (neg_le_self hd.le)).trans
    (le_mul_of_one_le_left (Excess.upper_pos _ _).le one_le_two)⟩

private theorem interpolate (hM : 0 < M) (hp : p ≠ 0) (hd : 0 < δ) (hu : δ < a/16) (hC : 0 < C)
    (i : Fin N) {x : ℝ}
    (ha : |x - Shape.target M (lower δ L) i p| ≤ C / (L.val:ℝ)^a)
    (hb : |x| ≤ C * upper δ L / height p ^ 2) :
    |x| ≤ (C + (M:ℝ)^2) * axialMajorant p.1 := by
  have hh := height_pos p
  have he : √(height p) / height p ^ 2 ≤ axialMajorant p.1 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast (height p) 2, ← Real.rpow_sub hh]
    exact (Real.rpow_le_rpow_of_exponent_le (height_ge p)
      (by norm_num : (1/2:ℝ)-((2:ℕ):ℝ) ≤ -(7/6))).trans (majorant_axis p (time_height p))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [← mul_div_assoc]
  rcases le_total ((L.val:ℝ)^a) (height p ^ 2) with h|h
  · exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right (sq_nonneg _))
        (large (by exact_mod_cast L.pos) (height_ge _) hd hu h) (Excess.upper_pos _ _).le
        (by positivity)) (sq_nonneg _))
  have hd := ha.trans (div_le_div_of_nonneg_left hC.le (pow_pos hh _) h)
  have ht := target_bound hM hp (Excess.lower_pos δ L) i
  have hx := (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub x _).trans hd)).trans
    (add_le_add le_rfl ht)
  rw [← add_div] at hx
  exact hx.trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr (height_ge _))) (sq_nonneg _))

variable [NeZero M]

theorem dominated_power (hp : Shape.Power N β ρ m M δ a) (hd : 0 < δ) (hu : δ < a/16) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ᶠ L in widths, ∀ i k j,
      |spectral N L β ρ m M δ i k j| ≤ g j := by
  obtain ⟨C,hC,h⟩ := hp
  refine ⟨_,summable_axialMajorant.mul_left (C + (M:ℝ)^2),?_⟩
  filter_upwards [h] with L hL i k j
  have hn := mul_nonneg (by positivity : 0 ≤ C + (M:ℝ)^2) (axialMajorant_nonneg j)
  by_cases hz : (j,k) = (0 : Frequency)
  · simpa only [spectral,ite_eq_left hz,abs_zero] using hn
  by_cases hf : fundamental L M (j,k)
  · rw [spectral_apply hf hz]
    exact interpolate (NeZero.pos _) hz hd hu hC i (hL _ (lower_mem hd L) i _ hf).1
      (hL _ (lower_mem hd L) i _ hf).2
  rw [spectral_outside hf,abs_zero]
  exact hn

theorem dominated (hp : Peaks N β ρ m M δ) (hd : 0 < δ) (hu : δ < 1/32) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ᶠ L in widths, ∀ i k j,
      |spectral N L β ρ m M δ i k j| ≤ g j :=
  dominated_power (power_half.mpr hp) hd (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sum
