module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Scaled
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The mean of a weighted square on a cube, between the first moment and the
weighted slopes. The weight enters with a power below 9/5, and the slopes with a
power below one of their energy. This replaces the maximum on small blocks in
continuity/scalar-variance/shell.md (13). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell

open Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {m : ℕ} {Q : Finset Site}

/-- The Hölder inequality for means. -/
theorem mean_split {f g : Site → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (h : α + β = 1)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    mean Q (fun x => f x ^ α * g x ^ β) ≤ mean Q f ^ α * mean Q g ^ β := by
  have h1 := holder_split (s := Q) hα hβ h (fun x _ => hf x) fun x _ => hg x
  have hc : (0:ℝ) ≤ Q.card := Nat.cast_nonneg _
  have h2 : (Q.card : ℝ) ^ α * (Q.card : ℝ) ^ β = Q.card := by
    rcases hc.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow hα.ne', zero_mul]
    · rw [← Real.rpow_add h0, h, Real.rpow_one]
  rw [mean, mean, mean, Real.div_rpow (Finset.sum_nonneg fun x _ => hf x) hc,
    Real.div_rpow (Finset.sum_nonneg fun x _ => hg x) hc, div_mul_div_comm, h2]
  exact div_le_div_of_nonneg_right h1 hc

/-- The energy of the slopes with the weights W, divided by the side. -/
def slack (a : Site) (m : ℕ) (W : LatticeBond → ℝ) (u : Site → ℝ) : ℝ :=
  (∑ e ∈ bondsIn (cube a m), slope u e ^ 2 / W e) / m

/-- The mean of the power 57 of the weights. -/
def strain (a : Site) (m : ℕ) (W : LatticeBond → ℝ) : ℝ :=
  (∑ e ∈ bondsIn (cube a m), W e ^ 57) / (m:ℝ) ^ 3

theorem slack_nonneg {W : LatticeBond → ℝ} (hW : ∀ e, 0 < W e) (u : Site → ℝ) :
    0 ≤ slack a m W u :=
  div_nonneg (Finset.sum_nonneg fun e _ => div_nonneg (sq_nonneg _) (hW e).le) (Nat.cast_nonneg m)

theorem strain_nonneg {W : LatticeBond → ℝ} (hW : ∀ e, 0 < W e) : 0 ≤ strain a m W :=
  div_nonneg (Finset.sum_nonneg fun e _ => pow_nonneg (hW e).le _) (by positivity)

theorem scaled_sq_le (hm : 0 < m) {W : LatticeBond → ℝ} (hW : ∀ e, 0 < W e) (u : Site → ℝ) :
    scaled (57/29) a m u ^ 2 ≤ slack a m W u * strain a m W ^ (1/57 : ℝ) := by
  have h1 := resistance (bondsIn (cube a m)) (g := slope u) (D := W) (fun e _ => slope_nonneg u e)
    (fun e _ => hW e) (p := 57/29) (by norm_num) (by norm_num)
  have e1 : (57/29 : ℝ) / (2 - 57/29) = ((57:ℕ):ℝ) := by norm_num
  have e2 : (2 - 57/29 : ℝ) / (57/29) = 1/57 := by norm_num
  simp only [e1, e2, Real.rpow_natCast] at h1
  let X := ∑ e ∈ bondsIn (cube a m), slope u e ^ (57/29 : ℝ)
  let Z := ∑ e ∈ bondsIn (cube a m), W e ^ 57
  have hX : 0 ≤ X := Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun e _ => pow_nonneg (hW e).le _
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hv : (0:ℝ) < (m:ℝ) ^ 3 := by positivity
  have e3 : ((X / (m:ℝ) ^ 3) ^ (1 / (57/29) : ℝ)) ^ 2 = (X / (m:ℝ) ^ 3) ^ (2 / (57/29) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hX hv.le)]
    norm_num
  rw [scaled_eq (by norm_num), slack, strain, mul_pow]
  change (m:ℝ) ^ 2 * ((X / (m:ℝ) ^ 3) ^ (1 / (57/29) : ℝ)) ^ 2 ≤ _ * (Z / (m:ℝ) ^ 3) ^ (1/57 : ℝ)
  rw [e3, Real.div_rpow hX hv.le, Real.div_rpow hZ hv.le]
  have e4 : ((m:ℝ) ^ 3) ^ (2 / (57/29) : ℝ) = (m:ℝ) ^ 3 * ((m:ℝ) ^ 3) ^ (1/57 : ℝ) := by
    nth_rw 2 [← Real.rpow_one ((m:ℝ) ^ 3)]
    rw [← Real.rpow_add hv]
    norm_num
  rw [e4]
  calc _ ≤ (m:ℝ) ^ 2 * (((∑ e ∈ bondsIn (cube a m), slope u e ^ 2 / W e) * Z ^ (1/57 : ℝ)) /
        ((m:ℝ) ^ 3 * ((m:ℝ) ^ 3) ^ (1/57 : ℝ))) := by gcongr
    _ = _ := by
      field_simp

theorem mean_centred_le (hm : 0 < m) (u : Site → ℝ) :
    mean (cube a m) (fun x => |u x - mean (cube a m) u|) ≤ 2 * mean (cube a m) fun x => |u x| := by
  have hQ := cube_nonempty a hm
  refine (mean_mono fun x _ => (abs_sub _ _).trans (add_le_add le_rfl (abs_mean_le _ u))).trans ?_
  rw [mean_add, mean_const hQ, two_mul]

/-- The centred part of the weighted square. -/
theorem mean_heavy_centred (hm : 0 < m) {D : Site → ℝ} (hD : ∀ x, 0 ≤ D x) {W : LatticeBond → ℝ}
    (hW : ∀ e, 0 < W e) (u : Site → ℝ) :
    mean (cube a m) (fun x => D x * |u x - mean (cube a m) u| ^ (2:ℝ)) ≤
      mean (cube a m) (fun x => D x ^ (30/17 : ℝ)) ^ (17/30 : ℝ) *
        ((2 * mean (cube a m) fun x => |u x|) ^ (1/10 : ℝ) * (sobolevConst (57/29) ^ (19/10 : ℝ) *
          (slack a m W u * strain a m W ^ (1/57 : ℝ)) ^ (19/20 : ℝ))) := by
  let Q := cube a m
  let y (x : Site) : ℝ := |u x - mean Q u|
  have hy (x : Site) : 0 ≤ y x := abs_nonneg _
  have hyq (x : Site) : 0 ≤ y x ^ (57/10 : ℝ) := Real.rpow_nonneg (hy x) _
  have h0 : 0 ≤ mean Q y := mean_nonneg fun x _ => hy x
  have h1 (x : Site) : D x * y x ^ (2:ℝ) = (D x ^ (30/17 : ℝ)) ^ (17/30 : ℝ) *
      (y x ^ (3/13 : ℝ) * (y x ^ (57/10 : ℝ)) ^ (10/13 : ℝ)) ^ (13/30 : ℝ) := by
    rw [← Real.rpow_mul (hD x), ← Real.rpow_mul (hy x), ← Real.rpow_add' (hy x) (by norm_num),
      ← Real.rpow_mul (hy x)]
    norm_num
  have h2 : mean Q (fun x => D x * y x ^ (2:ℝ)) ≤ mean Q (fun x => D x ^ (30/17 : ℝ)) ^ (17/30 : ℝ) *
      mean Q (fun x => y x ^ (3/13 : ℝ) * (y x ^ (57/10 : ℝ)) ^ (10/13 : ℝ)) ^ (13/30 : ℝ) := by
    simp only [h1]
    exact mean_split (by norm_num) (by norm_num) (by norm_num) (fun x => Real.rpow_nonneg (hD x) _)
      fun x => mul_nonneg (Real.rpow_nonneg (hy x) _) (Real.rpow_nonneg (hyq x) _)
  have h3 := mean_split (Q := Q) (f := y) (g := fun x => y x ^ (57/10 : ℝ)) (α := 3/13) (β := 10/13)
    (by norm_num) (by norm_num) (by norm_num) hy hyq
  have hm0 : 0 ≤ mean Q fun x => y x ^ (57/10 : ℝ) := mean_nonneg fun x _ => hyq x
  have h4 := centred_norm (a := a) (p := 57/29) (by norm_num) (by norm_num) hm u (q := 57/10)
    (by norm_num) (by norm_num)
  have hs := scaled_nonneg (57/29) a m u
  have hc : 0 ≤ sobolevConst (57/29) := (sobolevConst_pos (by norm_num) (by norm_num)).le
  have h5 : (mean Q fun x => y x ^ (57/10 : ℝ)) ^ (1/3 : ℝ) ≤ sobolevConst (57/29) ^ (19/10 : ℝ) *
      (slack a m W u * strain a m W ^ (1/57 : ℝ)) ^ (19/20 : ℝ) := by
    have h6 := Real.rpow_le_rpow (Real.rpow_nonneg hm0 _) h4 (by norm_num : (0:ℝ) ≤ 19/10)
    rw [← Real.rpow_mul hm0, Real.mul_rpow hc hs] at h6
    have e1 : (1 / (57/10) * (19/10) : ℝ) = 1/3 := by norm_num
    rw [e1] at h6
    refine h6.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc _))
    have h7 := Real.rpow_le_rpow (sq_nonneg _) (scaled_sq_le (a := a) hm hW u)
      (by norm_num : (0:ℝ) ≤ 19/20)
    refine le_trans (le_of_eq ?_) h7
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
    norm_num
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
    (mean_nonneg fun x _ => Real.rpow_nonneg (hD x) _) _))
  have h6 : 0 ≤ mean Q fun x => y x ^ (3/13 : ℝ) * (y x ^ (57/10 : ℝ)) ^ (10/13 : ℝ) :=
    mean_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hy x) _) (Real.rpow_nonneg (hyq x) _)
  refine (Real.rpow_le_rpow h6 h3 (by norm_num)).trans ?_
  rw [Real.mul_rpow (Real.rpow_nonneg h0 _) (Real.rpow_nonneg hm0 _), ← Real.rpow_mul h0,
    ← Real.rpow_mul hm0]
  have e2 : (3/13 * (13/30) : ℝ) = 1/10 := by norm_num
  have e3 : (10/13 * (13/30) : ℝ) = 1/3 := by norm_num
  rw [e2, e3]
  exact mul_le_mul (Real.rpow_le_rpow h0 (mean_centred_le hm u) (by norm_num)) h5
    (Real.rpow_nonneg hm0 _) (Real.rpow_nonneg (mul_nonneg zero_le_two
      (mean_nonneg fun x _ => abs_nonneg _)) _)

/-- The weighted square, where the weights are zero or at least one. -/
theorem mean_heavy (hm : 0 < m) {D : Site → ℝ} (hD : ∀ x, D x = 0 ∨ 1 ≤ D x) {W : LatticeBond → ℝ}
    (hW : ∀ e, 0 < W e) (u : Site → ℝ) :
    mean (cube a m) (fun x => D x * u x ^ 2) ≤
      2 * ((mean (cube a m) fun x => |u x|) ^ 2 * mean (cube a m) fun x => D x ^ (30/17 : ℝ)) +
        2 * (mean (cube a m) (fun x => D x ^ (30/17 : ℝ)) ^ (17/30 : ℝ) *
          ((2 * mean (cube a m) fun x => |u x|) ^ (1/10 : ℝ) * (sobolevConst (57/29) ^ (19/10 : ℝ) *
            (slack a m W u * strain a m W ^ (1/57 : ℝ)) ^ (19/20 : ℝ)))) := by
  let Q := cube a m
  have hD0 (x : Site) : 0 ≤ D x := (hD x).elim (fun h => h.ge) fun h => zero_le_one.trans h
  have h1 (x : Site) : D x ≤ D x ^ (30/17 : ℝ) := by
    rcases hD x with h | h
    · rw [h, Real.zero_rpow (by norm_num)]
    · simpa using Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ) ≤ 30/17)
  have h2 (x : Site) : D x * u x ^ 2 ≤ 2 * (D x * |u x - mean Q u| ^ (2:ℝ)) +
      2 * (mean Q fun x => |u x|) ^ 2 * D x ^ (30/17 : ℝ) := by
    have h3 : u x ^ 2 ≤ 2 * |u x - mean Q u| ^ (2:ℝ) + 2 * (mean Q fun x => |u x|) ^ 2 := by
      have h4 : mean Q u ^ 2 ≤ (mean Q fun x => |u x|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_mean_le Q u) 2
      rw [Real.rpow_two, sq_abs]
      nlinarith [sq_nonneg (u x - 2 * mean Q u)]
    calc D x * u x ^ 2 ≤ D x * (2 * |u x - mean Q u| ^ (2:ℝ) + 2 * (mean Q fun x => |u x|) ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (hD0 x)
      _ = 2 * (D x * |u x - mean Q u| ^ (2:ℝ)) + 2 * (mean Q fun x => |u x|) ^ 2 * D x := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1 x) (by positivity))
  refine (mean_mono fun x _ => h2 x).trans ?_
  rw [mean_add, mean_const_mul, mean_const_mul, mul_assoc 2 _ (mean Q _), add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mean_heavy_centred hm hD0 hW u) zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Shell
end
