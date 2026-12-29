module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Variation
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scalar bounds for powers applied to the transfer probe -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter

theorem one_sub_mul_pow_le {a : ℝ} (ha : a ∈ Set.Icc 0 1) (n : ℕ) :
    (1 - a) * a^n ≤ 1 / ((n : ℝ) + 1) := by
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ = (∑ _ ∈ Finset.range (n + 1), a^n) * (1 - a) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ (∑ j ∈ Finset.range (n + 1), a^j) * (1 - a) :=
      mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum fun j hj => pow_le_pow_of_le_one ha.1 ha.2
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (sub_nonneg.mpr ha.2)
    _ = 1 - a^(n + 1) := geom_sum_mul_neg a (n + 1)
    _ ≤ 1 := sub_le_self _ (pow_nonneg ha.1 _)

theorem test_power_bound (odd : Bool) (m n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    ‖((test odd m).eval (a : ℂ) - (test odd m).eval 1) * (a : ℂ)^n‖ ≤
      slope * (((m : ℝ) + 1) / ((n : ℝ) + 1)) := by
  have hz : (1 : ℝ) ∈ Set.Icc 0 (4/3) := ⟨zero_le_one, by norm_num⟩
  have hc := test_lipschitz odd m ⟨ha.1, ha.2.trans hz.2⟩ hz
  rw [abs_of_nonpos (sub_nonpos.mpr ha.2), neg_sub, Complex.ofReal_one] at hc
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg ha.1]
  calc
    _ ≤ (slope * ((m : ℝ) + 1) * (1 - a)) * a^n :=
      mul_le_mul_of_nonneg_right hc (pow_nonneg ha.1 _)
    _ = (slope * ((m : ℝ) + 1)) * ((1 - a) * a^n) := by ring
    _ ≤ (slope * ((m : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (one_sub_mul_pow_le ha n) (mul_nonneg slope_pos.le (by positivity))
    _ = _ := by ring

theorem low_power_bound {a κ r B : ℝ} (ha : a ∈ Set.Icc 0 1) (hκ : 0 < κ)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hlarge : 2 ≤ κ * r) (hband : 6 * B ≤ κ * r)
    (hread : (⌊κ * r⌋₊ : ℝ) * (1 - a) / (1 + a) ≤ B) :
    1 ≤ Real.exp (8 * B / κ) * a^⌊r⌋₊ := by
  let m : ℝ := (⌊κ * r⌋₊ : ℝ)
  let n : ℕ := ⌊r⌋₊
  have hm : κ * r / 2 ≤ m := by
    have hfloor : κ * r < m + 1 := Nat.lt_floor_add_one _
    linarith only [hfloor, hlarge]
  have hm' : 0 < m := by linarith only [hm, hlarge]
  have hn : (n : ℝ) ≤ r := Nat.floor_le (zero_le_one.trans hr)
  have hcost : m * (1 - a) ≤ B * (1 + a) :=
    (div_le_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ha.1)).mp hread
  have ha' : 1/2 ≤ a := by
    by_contra! h
    have hl := mul_lt_mul_of_pos_left (show (1/2 : ℝ) < 1 - a by linarith only [h]) hm'
    have hu := mul_le_mul_of_nonneg_left (show 1 + a ≤ 3/2 by linarith only [h]) hB
    linarith only [hm, hband, hcost, hl, hu]
  have hapos : 0 < a := (by norm_num : (0 : ℝ) < 1/2).trans_le ha'
  have hscaled : r * (1 - a) ≤ 4 * B / κ := by
    apply (le_div_iff₀ hκ).2
    have h₁ := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr ha.2)
    have h₂ := mul_le_mul_of_nonneg_left (show 1 + a ≤ 2 by linarith only [ha.2]) hB
    linarith only [h₁, hcost, h₂]
  have hlog : -Real.log a ≤ 2 * (1 - a) := by
    rw [← Real.log_inv]
    calc
      _ ≤ a⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hapos)
      _ = (1 - a) / a := by rw [sub_div, div_self hapos.ne', one_div]
      _ ≤ _ := (div_le_iff₀ hapos).2 (by
        have hh := mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr ha.2)
        linarith only [hh])
  have hfinal : -(n : ℝ) * Real.log a ≤ 8 * B / κ := by
    calc
      _ = (n : ℝ) * (-Real.log a) := by ring
      _ ≤ (n : ℝ) * (2 * (1 - a)) := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ r * (2 * (1 - a)) :=
        mul_le_mul_of_nonneg_right hn (mul_nonneg zero_le_two (sub_nonneg.mpr ha.2))
      _ = 2 * (r * (1 - a)) := by ring
      _ ≤ 2 * (4 * B / κ) := mul_le_mul_of_nonneg_left hscaled zero_le_two
      _ = _ := by ring
  have hexp : 1 ≤ Real.exp (8 * B / κ + (n : ℝ) * Real.log a) := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    linarith only [hfinal]
  rwa [Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hapos n)] at hexp

theorem low_power_eventually {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in atTop, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      (⌊κ * r⌋₊ : ℝ) * (1 - a) / (1 + a) ≤ B →
        1 ≤ Real.exp (8 * B / κ) * a^⌊r⌋₊ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 / κ),
    eventually_ge_atTop (6 * B / κ)] with r hr hlarge hband
  intro a ha hread
  rw [div_le_iff₀ hκ, mul_comm r κ] at hlarge hband
  exact low_power_bound ha hκ hr hB hlarge hband hread

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
