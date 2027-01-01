module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Approx.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Localize the two center variables before freezing the
scale. The actual scale ratio then belongs to a fixed interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open Equator.Quiet.Profile.Insertion (kernel)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Approx

variable {A C h : ℝ} {F : Point 2 → Point 2 → ℝ} {b : Point 2 → ℝ}
    {q : Point 2 → Point 2} {y z p : Point 2}

namespace Data

variable (d : Data A h F b q)

include d

theorem radius : 0 < A := zero_lt_one.trans_le d.one

theorem price : h ≤ A^3*h := le_mul_of_one_le_left d.positive.le (one_le_pow₀ d.one)

theorem tiny : h ≤ 1/100 := by linarith only [d.small,d.price]

theorem close : 12*h*A ≤ 1 := by
  have hi := pow_le_pow_right₀ d.one (show 1 ≤ (3:ℕ) by decide)
  rw [pow_one] at hi
  linarith only [mul_le_mul_of_nonneg_right hi d.positive.le,d.small,
    mul_pos d.positive d.radius]

theorem support (he : sample F b q h y z ≠ 0) :
    ‖y‖ ≤ A ∧ ‖y-z‖ ≤ 12*h*A ∧ ‖z‖ ≤ 2*A := by
  have hl := d.compact y z (right_ne_zero_of_mul he)
  have hi := right_ne_zero_of_mul (left_ne_zero_of_mul he)
  have hv := (lt_of_not_ge fun hq => hi (localKernel_large _ hq)).le
  have hr := mul_pos d.positive (d.regular y)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_le_iff₀ hr,norm_sub_rev] at hv
  have hd : ‖y-z‖ ≤ 12*h*A := hv.trans
    (by linarith only [mul_le_mul_of_nonneg_left (d.upper y
      ⟨y,z,right_ne_zero_of_mul he,by simp⟩) d.positive.le])
  exact ⟨hl,hd,by linarith only [norm_le_norm_add_norm_sub y z,hl,hd,
    mul_le_mul_of_nonneg_right d.tiny d.radius.le,d.radius]⟩

theorem ratio (hy : nearby F y) (hz : nearby F z) (hl : ‖y-z‖ ≤ 12*h*A) :
    |b z/b y - 1| ≤ 12*(A^3*h) := by
  have hb := d.regular y
  have hi := (inv_le_iff_one_le_mul₀ hb).mpr (d.lower y hy)
  rw [div_sub_one hb.ne',abs_div,abs_of_pos hb,abs_sub_comm,div_eq_mul_inv]
  exact (mul_le_mul ((d.slope y hy z hz).trans
    (mul_le_mul_of_nonneg_left hl d.radius.le)) hi (inv_pos.mpr hb).le
    (mul_nonneg d.radius.le (mul_nonneg (mul_nonneg (by norm_num) d.positive.le) d.radius.le))).trans_eq
    (by ring)

theorem parameters (hy : nearby F y) (hz : nearby F z) (hl : ‖y-z‖ ≤ 12*h*A) :
    input b q y z ∈ suitable ∧ dist (input b q y z) origin ≤ 12*(A^3*h) := by
  have hh := d.ratio hy hz hl
  have hi := abs_le.mp hh
  have hs := d.skew y
  constructor
  · refine ⟨⟨zero_le_one,by norm_num [input]⟩,⟨?_,?_⟩,?_⟩
    · change (1:ℝ)/64 ≤ b z/b y
      linarith only [hi.1,d.small]
    · change b z/b y ≤ 64
      linarith only [hi.2,d.small]
    · rw [mem_closedBall,dist_zero_right]
      exact hs.trans d.tiny
  simp only [input,origin,Prod.dist_eq,dist_self,Real.dist_eq,dist_zero_right,max_le_iff]
  exact ⟨by linarith only [d.price,d.positive],hh,by linarith only [d.price,d.positive,hs]⟩

end Data

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
