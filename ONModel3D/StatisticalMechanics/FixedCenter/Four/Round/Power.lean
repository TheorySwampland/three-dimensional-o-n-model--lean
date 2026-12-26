module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Round.Row
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Definition

/-! Scale conversion for effective intensity and the two cutoffs used
in the first stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round

variable {u a M h : ℝ} {r : Row}

namespace Tiny

variable (t : Tiny u)
include t

theorem one : u ≤ 1 := t.le.trans (by norm_num)

theorem exp {x y : ℝ} (hxy : x ≤ y) : u^y ≤ u^x :=
  Real.rpow_le_rpow_of_exponent_ge t.pos t.one hxy

theorem pay {x : ℝ} (hx : 8.005 ≤ x) : u^x ≤ amount u := t.exp hx

theorem pos_amount : 0 < amount u := Real.rpow_pos_of_pos t.pos _

theorem square (x : ℝ) : (u^x)^2 = u^(2*x) := by
  rw [mul_comm (2:ℝ), Real.rpow_mul t.pos.le, Real.rpow_two]

theorem root (x : ℝ) : Real.sqrt (u^x) = u^(x/2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul t.pos.le]
  congr 1
  ring

theorem shift (x : ℝ) {z : ℝ} (hz : x + 0.0002 ≤ z) :
    u ^ z ≤ u ^ x / 4096 := by
  refine (t.exp hz).trans ?_
  rw [Real.rpow_add t.pos, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left t.small (Real.rpow_nonneg t.pos.le _)

theorem scale {x z : ℝ} (hz : x + 0.0002 ≤ z) :
    4096 * u ^ z ≤ u ^ x := by linarith only [t.shift x hz]

theorem deviation (r : Row) (a : ℝ) :
    (r.error u)^2 / (u^a/8)^4 ≤ r.tail u a := by
  rw [Row.error, Row.tail, t.square, div_pow]
  have he : (u^a)^4 = u^(4*a) := by
    rw [mul_comm (4:ℝ), Real.rpow_mul t.pos.le, Real.rpow_ofNat]
  rw [he, div_div_eq_mul_div, mul_comm _ ((8:ℝ)^4), mul_div_assoc, ← Real.rpow_sub t.pos]
  norm_num
  apply t.scale
  linarith

theorem cutoff (hL : a + 0.0002 ≤ r.L) : r.cut u ≤ u ^ a / 8 :=
  (t.shift a hL).trans (div_le_div_of_nonneg_left (Real.rpow_nonneg t.pos.le _) (by norm_num)
    (by norm_num))

theorem rate (r : Row) : Sweep.rate u (r.info u) = r.error u := by
  rw [Sweep.rate, Row.info, Row.error, t.root, ← Real.rpow_add t.pos]
  congr 1
  ring

theorem intensity (r : Row) : 19 * u ^ r.e ≤ r.info u := by
  have h₁ := t.scale (x := r.e - 0.0002) (z := r.e) (by linarith)
  unfold Row.info
  linarith only [h₁, Real.rpow_nonneg t.pos.le r.e]

theorem info_le (hr : Basic r) : r.info u ≤ 1 :=
  Real.rpow_le_one t.pos.le t.one (by linarith only [hr.low] : 0 ≤ r.e - 0.0002)

theorem info_ge (hr : Basic r) : u^10 ≤ r.info u := by
  rw [← Real.rpow_natCast]
  exact t.exp (by norm_num; linarith only [hr.high])

theorem prob_le (hr : Basic r) : r.prob u ≤ 1/2 := by
  have he := t.exp hr.pos
  rw [Real.rpow_one] at he
  exact he.trans t.le

theorem cut_le (hr : Basic r) : r.cut u ≤ 1 :=
  Real.rpow_le_one t.pos.le t.one hr.cut

end Tiny

theorem Band.mpos (g : Band u a M h) : 0 < M :=
  (div_pos (Real.rpow_pos_of_pos g.pos _) (by norm_num)).trans_le g.low

theorem Band.hit (g : Band u a M h) (r : Row) :
    M * (h / r.prob u) ≤ 2 * u^(Q - r.b) := by
  rw [Row.prob, ← mul_div_assoc, mul_comm M, Real.rpow_sub g.pos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right g.product (Real.rpow_nonneg g.pos.le _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Round
end
