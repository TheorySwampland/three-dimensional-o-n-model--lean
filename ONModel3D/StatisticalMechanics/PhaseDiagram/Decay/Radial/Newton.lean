module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius

/-! A regularized Newton potential on the lattice, used in place of the exact
lattice Green function in arrival/radial.md. Its inserted Laplacian is positive
and decays like the fifth power, so it acts as a point source up to a
negligible spread. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Infrared (step)

/-- The inverse Euclidean distance with a fixed regularization length. -/
def newton (x : Site) : ℝ := 1 / Real.sqrt (400 + square x)

private theorem base_pos (x : Site) : 0 < 400 + square x := by linarith [square_nonneg x]

theorem newton_pos (x : Site) : 0 < newton x :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (base_pos x))

@[simp] theorem newton_neg (x : Site) : newton (-x) = newton x := by
  rw [newton, newton, square_neg]

private theorem rad_le_sqrt (x : Site) : (1 + rad x : ℝ) / 2 ≤ Real.sqrt (400 + square x) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [rad_sq_le_square x, sq_nonneg ((rad x : ℝ) - 1)]

private theorem sqrt_le_rad (x : Site) : Real.sqrt (400 + square x) ≤ 20 * (1 + rad x) := by
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [square_le x, (Nat.cast_nonneg (rad x) : (0:ℝ) ≤ rad x)]

theorem newton_le (x : Site) : newton x ≤ 2 / (1 + rad x) := by
  rw [newton, div_le_div_iff₀ (Real.sqrt_pos.mpr (base_pos x)) (by positivity)]
  linarith [rad_le_sqrt x]

theorem le_newton (x : Site) : (1/20) / (1 + rad x) ≤ newton x := by
  rw [newton, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (base_pos x))]
  linarith [sqrt_le_rad x]

private theorem slope_of {x y : Site} (hy : rad x ≤ rad y + 1)
    (hs : |square y - square x| ≤ 2 * (1 + rad x)) :
    |newton y - newton x| ≤ 32 / (1 + rad x)^2 := by
  set u := Real.sqrt (400 + square x)
  set v := Real.sqrt (400 + square y)
  have hu : 0 < u := Real.sqrt_pos.mpr (base_pos x)
  have hv : 0 < v := Real.sqrt_pos.mpr (base_pos y)
  have hu2 : u^2 = 400 + square x := Real.sq_sqrt (base_pos x).le
  have hv2 : v^2 = 400 + square y := Real.sq_sqrt (base_pos y).le
  set a : ℝ := 1 + rad x
  have ha : 0 < a := by positivity
  have hua : a / 2 ≤ u := rad_le_sqrt x
  have hya : (rad x : ℝ) ≤ rad y + 1 := by exact_mod_cast hy
  have hva : a / 4 ≤ v := by
    refine le_trans ?_ (rad_le_sqrt y)
    have : a = 1 + rad x := rfl
    linarith [(Nat.cast_nonneg (rad y) : (0:ℝ) ≤ rad y)]
  have he : newton y - newton x = -(square y - square x) / (u * v * (u + v)) := by
    change 1 / v - 1 / u = _
    rw [show square y - square x = v^2 - u^2 by rw [hu2, hv2]; ring]
    field_simp
    ring
  have hd : a^3 / 16 ≤ u * v * (u + v) := by
    calc a^3 / 16 = a / 2 * (a / 4) * (a / 2) := by ring
      _ ≤ u * v * (u + v) := by gcongr; linarith
  rw [he, abs_div, abs_neg, abs_of_pos (by positivity : 0 < u * v * (u + v))]
  refine (div_le_div₀ (by positivity) hs (by positivity) hd).trans_eq ?_
  field_simp
  norm_num

theorem newton_add_step (x : Site) (k : Fin 3) :
    |newton (x + step k) - newton x| ≤ 32 / (1 + rad x)^2 :=
  have := abs_le.mp (abs_le_rad x k)
  slope_of (rad_le_add_step x k) (square_add_step x k ▸ abs_le.mpr ⟨by linarith, by linarith⟩)

theorem newton_sub_step (x : Site) (k : Fin 3) :
    |newton (x - step k) - newton x| ≤ 32 / (1 + rad x)^2 :=
  have := abs_le.mp (abs_le_rad x k)
  slope_of (rad_le_sub_step x k) (square_sub_step x k ▸ abs_le.mpr ⟨by linarith, by linarith⟩)

theorem newton_sub_inverse {x : Site} (hx : x ≠ 0) :
    |newton x - 1 / Real.sqrt (square x)| ≤ 400 / (rad x : ℝ)^3 := by
  have hr : (0:ℝ) < rad x := by
    exact_mod_cast Nat.pos_of_ne_zero (mt rad_eq_zero.mp hx)
  have hp : 0 < square x := (pow_pos hr 2).trans_le (rad_sq_le_square x)
  set u := Real.sqrt (400 + square x)
  set v := Real.sqrt (square x)
  have hu : 0 < u := Real.sqrt_pos.mpr (base_pos x)
  have hv : 0 < v := Real.sqrt_pos.mpr hp
  have hu2 : u^2 = 400 + square x := Real.sq_sqrt (base_pos x).le
  have hv2 : v^2 = square x := Real.sq_sqrt hp.le
  have hrv : (rad x : ℝ) ≤ v := Real.le_sqrt_of_sq_le (rad_sq_le_square x)
  have hvu : v ≤ u := Real.sqrt_le_sqrt (by linarith)
  have he : newton x - 1 / v = -400 / (u * v * (u + v)) := by
    change 1 / u - 1 / v = _
    rw [show (-400:ℝ) = v^2 - u^2 by rw [hu2, hv2]; ring]
    field_simp
    ring
  have hd : (rad x : ℝ)^3 ≤ u * v * (u + v) := by
    calc (rad x : ℝ)^3 = rad x * rad x * rad x := by ring
      _ ≤ u * v * (u + v) := by gcongr <;> linarith
  rw [he, abs_div, abs_of_pos (by positivity : 0 < u * v * (u + v))]
  norm_num
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd

/-- The inverse square root to third order. -/
theorem inv_sqrt_expand {t : ℝ} (ht : |t| ≤ 1/2) :
    |1 / Real.sqrt (1 + t) - (1 - t/2 + 3*t^2/8 - 5*t^3/16)| ≤ t^4 := by
  obtain ⟨h1,h2⟩ := abs_le.mp ht
  have hw : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  have hw2 : Real.sqrt (1 + t)^2 = 1 + t := Real.sq_sqrt (by linarith)
  set w := Real.sqrt (1 + t)
  have h4 : 0 ≤ t^4 := by positivity
  have hs : t^2 ≤ 1/4 := by nlinarith
  have hq : 1/2 ≤ 1 - t/2 + 3*t^2/8 - 5*t^3/16 := by nlinarith [sq_nonneg t]
  set q := 1 - t/2 + 3*t^2/8 - 5*t^3/16 with hqd
  have hc : q^2 * (1+t) = 1 + t^4 * (-35/64 + 14/64*t - 35/256*t^2 + 25/256*t^3) := by
    rw [hqd]; ring
  have hm : 5/8 ≤ q * (1+t) := by
    rw [hqd]; nlinarith [sq_nonneg t, sq_nonneg (t^2), mul_nonneg h4 (sq_nonneg t)]
  have h3 : |t^3| ≤ 1/8 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) ht 3).trans_eq (by norm_num)
  obtain ⟨h5,h6⟩ := abs_le.mp h3
  rw [abs_le]
  constructor
  · suffices hh : (q - t^4) * w ≤ 1 by
      have := (le_div_iff₀ hw).mpr hh
      linarith
    refine (le_abs_self _).trans ((sq_le_one_iff_abs_le_one _).mp ?_)
    rw [mul_pow, hw2]
    have : (q - t^4)^2 * (1+t) = q^2 * (1+t) - t^4 * (2 * (q * (1+t)) - t^4 * (1+t)) := by ring
    rw [this, hc]
    have h7 : t^4 * (1+t) ≤ 3/2 := by nlinarith [sq_nonneg t]
    nlinarith [mul_nonneg h4 (by nlinarith : (0:ℝ) ≤
      2 * (q * (1+t)) - t^4 * (1+t) - (-35/64 + 14/64*t - 35/256*t^2 + 25/256*t^3))]
  · suffices hh : 1 ≤ (q + t^4) * w by
      have := (div_le_iff₀ hw).mpr hh
      linarith
    refine (one_le_sq_iff₀ (mul_nonneg (by linarith) hw.le)).mp ?_
    rw [mul_pow, hw2]
    have : (q + t^4)^2 * (1+t) = q^2 * (1+t) + t^4 * (2 * (q * (1+t)) + t^4 * (1+t)) := by ring
    rw [this, hc]
    have h7 : 0 ≤ t^4 * (1+t) := mul_nonneg h4 (by linarith)
    nlinarith [mul_nonneg h4 (by nlinarith : (0:ℝ) ≤
      2 * (q * (1+t)) + t^4 * (1+t) + (-35/64 + 14/64*t - 35/256*t^2 + 25/256*t^3))]

private theorem scaled_expand {r h : ℝ} (hr : 400 ≤ r) (hh : h^2 ≤ 9*r) :
    |1 / Real.sqrt (r+h) - 1 / Real.sqrt r *
      (1 - h/r/2 + 3*(h/r)^2/8 - 5*(h/r)^3/16)| ≤ 1 / Real.sqrt r * (81/r^2) := by
  have h0 : 0 < r := by linarith
  have ht2 : (h/r)^2 ≤ 9/r := by
    rw [div_pow, div_le_div_iff₀ (by positivity) h0]
    nlinarith
  have hs : 9/r ≤ 1/4 := by
    rw [div_le_div_iff₀ h0 (by norm_num)]
    linarith
  have ht : |h/r| ≤ 1/2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
  have he : 1 / Real.sqrt (r+h) = 1 / Real.sqrt r * (1 / Real.sqrt (1+h/r)) := by
    rw [show r+h = r*(1+h/r) by field_simp, Real.sqrt_mul h0.le]
    field_simp
  rw [he, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt r)]
  refine mul_le_mul_of_nonneg_left ((inv_sqrt_expand ht).trans ?_) (by positivity)
  calc (h/r)^4 = ((h/r)^2)^2 := by ring
    _ ≤ (9/r)^2 := pow_le_pow_left₀ (sq_nonneg _) ht2 2
    _ = 81/r^2 := by rw [div_pow]; norm_num

private theorem pair_expand {r b : ℝ} (hr : 400 ≤ r) (hb : b^2 ≤ r) :
    |(1 / Real.sqrt r - 1 / Real.sqrt (r+(2*b+1))) +
      (1 / Real.sqrt r - 1 / Real.sqrt (r+(-2*b+1))) -
      1 / Real.sqrt r * (1/r - 3/8*(2+8*b^2)/r^2 + 5/16*(2+24*b^2)/r^3)| ≤
      1 / Real.sqrt r * (162/r^2) := by
  have h0 : r ≠ 0 := by linarith
  have h1 := scaled_expand hr (h := 2*b+1) (by nlinarith [sq_nonneg (b-1)])
  have h2 := scaled_expand hr (h := -2*b+1) (by nlinarith [sq_nonneg (b+1)])
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · rw [← abs_neg]
    congr 1
    field_simp
    ring
  · ring

private theorem lap_expand (x : Site) :
    newton x * (700/(400 + square x)^2) ≤ lap newton x ∧
      lap newton x ≤ newton x * (1700/(400 + square x)^2) := by
  have hr : 400 ≤ 400 + square x := by linarith [square_nonneg x]
  set r := 400 + square x
  have h0 : 0 < r := by linarith
  have hp (k : Fin 3) := pair_expand hr (b := x k) ((coord_sq_le_square x k).trans
    (by linarith : square x ≤ r))
  have hl : lap newton x = ∑ k, ((1 / Real.sqrt r - 1 / Real.sqrt (r+(2*(x k:ℝ)+1))) +
      (1 / Real.sqrt r - 1 / Real.sqrt (r+(-2*(x k:ℝ)+1)))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [newton, newton, newton, square_add_step, square_sub_step,
      show 400 + (square x + 2 * x k + 1) = r + (2*(x k:ℝ)+1) by simp only [r]; ring,
      show 400 + (square x - 2 * x k + 1) = r + (-2*(x k:ℝ)+1) by simp only [r]; ring]
  have hS : (x 0:ℝ)^2 + (x 1:ℝ)^2 + (x 2:ℝ)^2 = r - 400 := by
    rw [← Fin.sum_univ_three (fun k => (x k:ℝ)^2)]
    exact (add_sub_cancel_left _ _).symm
  have hf : 0 < 1 / Real.sqrt r := one_div_pos.mpr (Real.sqrt_pos.mpr h0)
  change 1 / Real.sqrt r * _ ≤ _ ∧ _ ≤ 1 / Real.sqrt r * _
  set f := 1 / Real.sqrt r
  have hm : ∑ k, f * (1/r - 3/8*(2+8*(x k:ℝ)^2)/r^2 + 5/16*(2+24*(x k:ℝ)^2)/r^3) =
      f * ((4821/4)/r^2 - (23985/8)/r^3) := by
    rw [← Finset.mul_sum, Fin.sum_univ_three]
    congr 1
    have : (x 0:ℝ)^2 = r - 400 - (x 1:ℝ)^2 - (x 2:ℝ)^2 := by linarith
    rw [this]
    field_simp
    ring
  have hd : |lap newton x - f * ((4821/4)/r^2 - (23985/8)/r^3)| ≤ f * (486/r^2) := by
    rw [hl, ← hm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hp k).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hc : (23985/8)/r^3 ≤ 8/r^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos h0 2]
  have hc0 : 0 ≤ (23985/8)/r^3 := by positivity
  have hi : 0 < 1/r^2 := by positivity
  obtain ⟨h1,h2⟩ := abs_le.mp hd
  have h3 : 700/r^2 ≤ ((4821/4)/r^2 - (23985/8)/r^3) - 486/r^2 := by
    simp only [div_eq_mul_inv] at hc hc0 hi ⊢
    linarith
  have h4 : ((4821/4)/r^2 - (23985/8)/r^3) + 486/r^2 ≤ 1700/r^2 := by
    simp only [div_eq_mul_inv] at hc hc0 hi ⊢
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hf.le
  have h6 := mul_le_mul_of_nonneg_left h4 hf.le
  constructor <;> linarith

theorem lap_newton_pos (x : Site) : 0 < lap newton x :=
  (mul_pos (newton_pos x) (div_pos (by norm_num) (pow_pos (base_pos x) 2))).trans_le
    (lap_expand x).1

theorem lap_newton_nonneg (x : Site) : 0 ≤ lap newton x := (lap_newton_pos x).le

theorem lap_newton_le (x : Site) : lap newton x ≤ 54400 / (1 + rad x : ℝ)^5 := by
  refine (lap_expand x).2.trans ?_
  have ha : (0:ℝ) < 1 + rad x := by positivity
  have hq : (1 + rad x : ℝ)^2 / 4 ≤ 400 + square x := by
    nlinarith [rad_sq_le_square x, sq_nonneg ((rad x : ℝ) - 1)]
  calc newton x * (1700/(400 + square x)^2)
      ≤ 2 / (1 + rad x) * (1700/((1 + rad x : ℝ)^2 / 4)^2) := by
        have := base_pos x
        refine mul_le_mul (newton_le x) ?_ (by positivity) (by positivity)
        gcongr
    _ = 54400 / (1 + rad x : ℝ)^5 := by field_simp; norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
