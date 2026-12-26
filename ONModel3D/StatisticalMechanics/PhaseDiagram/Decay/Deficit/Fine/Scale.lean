module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Position

/-! Pick the layer of each small cell separately, slow/fine.md (6).
The layer ratio is between the hundredth power and the square root of the
inverse relative cell size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Cumulant

variable {M L x ε : ℝ} {J l d : ℕ}

/-- Distance at which a failure of separation is charged to the position count. -/
def margin (M L : ℝ) (d : ℕ) : ℝ := M^10 * L * (L / d) ^ (-(1/200) : ℝ)

/-- The selected layer lies between the cell and the macroscopic scale. -/
structure Layer (M L : ℝ) (d J l : ℕ) : Prop where
  pos : 1 ≤ l
  top : l ≤ J
  small : (L/d)^(1/100 : ℝ) ≤ L / M^l
  large : L / M^l ≤ (L/d)^(1/2 : ℝ)

theorem ratio_power {a b : ℕ} (hb : 0 < b) (ha : 100 * a ≤ 49 * b) (hM : 1 < M) (hx : M^b ≤ x) :
    M^a * x^(1/100 : ℝ) ≤ x^(1/2 : ℝ) := by
  have hm : 0 < M := by linarith
  have hx1 := (one_le_pow₀ hM.le).trans hx
  have he : M^a ≤ x^((a:ℝ)/b : ℝ) := by
    refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hx (by positivity : (0:ℝ) ≤ (a:ℝ)/b))
    rw [← Real.rpow_natCast_mul hm.le, show (b:ℝ) * (a/b) = a by field_simp,
      Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ x^(1/100:ℝ))).trans ?_
  rw [← Real.rpow_add (one_pos.trans_le hx1)]
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have hi : (100:ℝ)*a ≤ 49*b := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [← le_sub_iff_add_le,div_le_iff₀ hb']
  linarith

theorem ratio_root (hM : 1 < M) (hx : M^40 ≤ x) :
    M^13 * x^(1/100 : ℝ) ≤ x^(1/2 : ℝ) :=
  ratio_power (a := 13) (b := 40) (by norm_num) (by norm_num) hM hx

theorem layer_from (hM : 1 < M) (hL : 1 ≤ L) {a b : ℕ} (ha : 0 < a) (hb : a < b)
    (hc : 100 * a ≤ 49 * b) (hJ : L ≤ M^a * M^J)
    (hd : 1 ≤ d) (hx : M^b ≤ L/d) : ∃ l, Layer M L d J l := by
  have hM0 : 0 < M := by linarith
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  set x := L / d
  have hx1 : 1 ≤ x := (one_le_pow₀ hM.le).trans hx
  have hx0 := one_pos.trans_le hx1
  have hxl : x ≤ L := div_le_self hL0.le hd1
  set q := x^(1/100 : ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hx1 (by norm_num)
  have hq0 := one_pos.trans_le hq
  have hmq : M ≤ L/q := by
    rw [le_div_iff₀ hq0]
    calc M * q ≤ M^a * q := mul_le_mul_of_nonneg_right (le_self_pow₀ hM.le ha.ne') hq0.le
      _ ≤ x^(1/2 : ℝ) := ratio_power (ha.trans hb) hc hM hx
      _ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ L := by rw [Real.rpow_one]; exact hxl
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near (hM.le.trans hmq) hM
  have hj1 : 1 ≤ j := by
    by_contra! hz
    rw [show j = 0 by omega, zero_add, pow_one] at hj'
    exact hj'.not_ge hmq
  have hJ1 : 1 ≤ J := by
    by_contra! hz
    rw [show J = 0 by omega, pow_zero, mul_one] at hJ
    exact (pow_lt_pow_right₀ hM hb).not_ge (hx.trans (hxl.trans hJ))
  refine ⟨min j J, le_min hj1 hJ1, min_le_right _ _, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hq0).mp ((pow_le_pow_right₀ hM.le (min_le_left j J)).trans hj)
  · refine le_trans ?_ (ratio_power (ha.trans hb) hc hM hx)
    rcases le_total j J with h | h
    · rw [min_eq_left h, div_le_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hq0).mp hj'
      rw [pow_succ] at h1
      calc L ≤ M^j * M * q := h1.le
        _ ≤ M^j * M^a * q := by gcongr; exact le_self_pow₀ hM.le ha.ne'
        _ = _ := by unfold q x; ring
    · rw [min_eq_right h]
      exact ((div_le_iff₀ (by positivity)).mpr hJ).trans (le_mul_of_one_le_right (by positivity) hq)

theorem exists_layer (hM : 1 < M) (hL : 1 ≤ L) (hJ : L ≤ M^13 * M^J)
    (hd : 1 ≤ d) (hx : M^40 ≤ L/d) : ∃ l, Layer M L d J l :=
  layer_from (a := 13) (b := 40) hM hL (by decide) (by decide) (by decide) hJ hd hx

theorem Layer.side (h : Layer M L d J l) (hM : 1 < M) (hL : 1 ≤ L) (hd : 1 ≤ d)
    (hx : 1 ≤ L/d) : (d:ℝ) ≤ M^l ∧ √((d:ℝ) / M^l) ≤ (L/d)^(-(1/4):ℝ) := by
  have hM0 : 0 < M := by linarith
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  have he : (d:ℝ)/M^l = (L/M^l)/(L/d) := by field_simp
  have h1 : (d:ℝ)/M^l ≤ (L/d)^(-(1/2):ℝ) := by
    rw [he, show (-(1/2):ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub (by positivity), Real.rpow_one]
    exact div_le_div_of_nonneg_right h.large (by positivity)
  refine ⟨(div_le_one (by positivity)).mp (h1.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num))), ?_⟩
  rw [Real.sqrt_eq_rpow]
  refine (Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [← Real.rpow_mul (by positivity)]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
