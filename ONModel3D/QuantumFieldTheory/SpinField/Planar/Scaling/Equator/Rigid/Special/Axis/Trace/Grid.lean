module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform transverse domination for arbitrary realizing meshes.
The exponent is strictly below the dimension of the spatial plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian Threshold QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {a : ℕ → Spacing}

private theorem ratio {k n : ℕ} (hk : 1 ≤ k) (hn : 0 < n) {d : ℝ}
    (hd : 0 < d) (hle : n * d ≤ (6:ℝ) * k) :
    ((n : ℝ) / (min k n : ℕ)) ^ ((3:ℝ) / 2) ≤
      (6:ℝ) ^ ((3:ℝ) / 2) * (1 + d ^ (-(3 / 2:ℝ))) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases le_total k n with h | h
  · rw [min_eq_left h]
    have hx : (n : ℝ) / k ≤ 6 / d := (div_le_div_iff₀ hq hd).mpr hle
    refine (Real.rpow_le_rpow (by positivity) hx (by norm_num : (0:ℝ) ≤ 3 / 2)).trans ?_
    rw [Real.div_rpow (by norm_num) hd.le,div_eq_mul_inv,Real.rpow_neg hd.le]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  · rw [min_eq_right h, div_self hp.ne',Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (by norm_num)) (by simp only [le_add_iff_nonneg_right]; positivity)

theorem transverse_grid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ (x y : Point 2) (d : ℝ), 0 < d → d ≤ 2 * ‖x-y‖ →
      |grid ν (probeUnit ν S p) (a j) x y| ≤ C * (1 + d ^ (-(3/2:ℝ))) := by
  obtain ⟨η,h⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,D,_,hD,hb⟩ := h.powers
  obtain ⟨A,hA,hpoint⟩ := Rigid.point hν
  have hf := probe_axis hν hS hp ha hl
  let B := |line Q 1| + 1
  have hB : 0 < B := by unfold B; positivity
  have hu : line Q 1 < B := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨2 * A * D * (6:ℝ) ^ ((3:ℝ) / 2) * B,by positivity,?_⟩
  filter_upwards [hf.eventually_le_const hu,ha.eventually_le_const zero_lt_one]
    with j hj hsmall x y d hd hxy
  let n := meshRadius (a j)
  have hn : 0 < n := meshRadius_pos _
  let z := cell (a j) x - cell (a j) y
  let u := (probeUnit ν S p (a j)).val ^ 2
  have hu' : 0 ≤ u := sq_nonneg _
  change |u * twoPoint ν z| ≤ _
  rw [abs_of_nonneg (mul_nonneg hu' (twoPoint_nonneg hν _))]
  obtain ⟨k,hk,hk',hz⟩ := hpoint z
  let r := min k n
  have hr : 1 ≤ r := le_min hk hn
  have hq : r ≤ n := min_le_right _ _
  have hx := ratio hk hn hd (by
    have h₁ := (cell_gap (a j) x y).trans (mul_le_mul_of_nonneg_left hk' (a j).property.le)
    have h₂ := mul_le_mul_of_nonneg_left (hxy.trans
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))) (Nat.cast_nonneg (α := ℝ) n)
    have h₃ : (n:ℝ) * (a j).val ≤ 1 := meshRadius_mul_le_one hsmall
    linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) k)])
  have ht' : 1 ≤ (n : ℝ) / r :=
    (one_le_div (Nat.cast_pos.mpr hr)).mpr (Nat.cast_le.mpr hq)
  have hpow := Real.rpow_le_rpow_of_exponent_le ht'
    (show 3 / 2 - η ≤ (3/2 : ℝ) from sub_le_self _ h.gap.le)
  have hratio := (hb r n hr hq).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow.trans hx) hD.le) (axial_nonneg hν _))
  have hbound := hz.trans (mul_le_mul_of_nonneg_left
    ((axial_antitone hν (show r ≤ k from min_le_left _ _)).trans hratio) hA.le)
  refine (mul_le_mul_of_nonneg_left hbound hu').trans ?_
  rw [mul_right_comm _ B]
  change u * (axial ν n / 2) ≤ B at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
