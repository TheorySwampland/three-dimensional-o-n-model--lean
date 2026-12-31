module

public import ONModel3D.StatisticalMechanics.Cylinder.Propagate.Scaled
import ONModel3D.StatisticalMechanics.Cylinder.Linear.Spectrum
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Origin
import Mathlib.Tactic

/-! The derivative in the scaled field has the same conversion factor
as the quadratic term after dividing the magnetization by its bulk value. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter Shape
open Excess (lower upper)

variable {N L : ℕ+} {β ρ m d t a b C : ℝ} {M : ℕ} [NeZero M]

private theorem residual (hρ : 0 < ρ) (hm : 0 < m) {q : ℝ}
    (hb : |a*b + q^2| ≤ C * (L.val:ℝ)^(4 - 1/100:ℝ)) :
    |a/m * (ρ / m^2 * (scaleField L ρ m * b / (L.val:ℝ)^2)) +
      (ρ / m^2 * (q / (L.val:ℝ)^2))^2| ≤
        (ρ / m^2)^2 * C * (L.val:ℝ)^(-(1/100):ℝ) := by
  have hl := width_pos L
  have hp : 0 < (ρ / m^2)^2 / (L.val:ℝ)^4 := by positivity
  have he : a/m * (ρ / m^2 * (scaleField L ρ m * b / (L.val:ℝ)^2)) +
      (ρ / m^2 * (q / (L.val:ℝ)^2))^2 =
      (ρ / m^2)^2 / (L.val:ℝ)^4 * (a*b + q^2) := by
    rw [scaleField]
    field_simp
  rw [he,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hb hp.le).trans_eq ?_
  rw [sub_eq_add_neg,Real.rpow_add hl,Real.rpow_ofNat]
  field_simp

private theorem relative {K : ℝ} (hm : 0 < m)
    (ha : |a-m| ≤ K * (L.val:ℝ)^(-(1/200):ℝ)) :
    |a/m-1| ≤ K/m * (L.val:ℝ)^(-(1/200):ℝ) := by
  rw [show a/m-1 = (a-m)/m by field_simp,abs_div,abs_of_pos hm,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ha hm.le

theorem normalized (hβ : 0 ≤ β) (hρ : 0 < ρ) (hm : 0 < m)
    (hr : Connected.Riccati N β ρ m M d) (hM : Magnetization N β ρ m M d) :
    Normalized N β ρ m M d := by
  obtain ⟨C,hC,hq⟩ := hr
  obtain ⟨K,hK,ha⟩ := hM
  let B := max (K/m) ((ρ/m^2)^2 * C)
  have hB : 0 < B := (div_pos hK hm).trans_le (le_max_left ..)
  have hx := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/200)).comp
    Skew.width_limit).const_mul B
  rw [mul_zero] at hx
  refine ⟨B,hB,?_⟩
  filter_upwards [hq,ha,Shape.even,hx.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with L hqL haL he hu t ht
  have ht' := (Excess.lower_pos d L).trans_le ht.1
  have hl := width_pos L
  have h1 : |magnetic N L β ρ m M t / m - 1| ≤ B * (L.val:ℝ)^(-(1/200):ℝ) :=
    (relative hm (haL t ht)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  refine ⟨?_,h1,?_⟩
  · linarith only [(abs_le.mp (h1.trans hu)).1]
  intro j hj k hk
  obtain ⟨b,hder,hb⟩ := hqL t ht j k hk
  refine ⟨mul_nonneg (by positivity : 0 ≤ ρ / m^2)
    (div_nonneg (spectrum_nonneg ..) (sq_nonneg _)),?_,
    ρ / m^2 * (scaleField L ρ m * b / (L.val:ℝ)^2),?_,?_⟩
  · calc
      _ ≤ scaledSpectrum N L β ρ m M t j 0 :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (Linear.spectrum_le_zero he hβ j k) (sq_nonneg _)) (by positivity : 0 ≤ ρ / m^2)
      _ = _ := by
        rw [scaledSpectrum, spectrum_zero L β hρ hm M ht' hj, Shape.field]
        field_simp
  · exact (hder.div_const ((L.val:ℝ)^2)).const_mul (ρ/m^2)
  · exact (residual hρ hm hb).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
