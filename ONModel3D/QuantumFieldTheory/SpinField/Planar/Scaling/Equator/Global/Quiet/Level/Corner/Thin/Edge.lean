module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Shadow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A step on a null plane with a flat central part. On the second
tilted plane the negative part of the product of the null coordinates
is uniformly bounded, independently of the depth of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (tilt plane)

/-- The step separating the two spacelike moves. -/
def edge (a m h : ℝ) (x : ℝ) : ℝ := if |x| < a+7*m then -(2*h) else 0

variable {a m h r : ℝ} {z : ℂ}

/-- A point strictly above the central plateau is in the cut if its
causal reach is smaller than the remaining horizontal margin. -/
private theorem plateau {p : Point} (hm : 0 < m) (hq : 0 < p.1) (hv : -(2*h) < p.2.2)
    (hx : |p.2.1| < a+5*m) (hb : -(p.1*p.2.2) < (2*m)^2) : p ∈ region (edge a m h) := by
  let S := {x : Point | 0 < x.1 ∧ -(2*h) < x.2.2 ∧ |x.2.1| < a+5*m ∧ -(x.1*x.2.2) < (2*m)^2}
  have ho : IsOpen S :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const).inter
          (isOpen_lt (continuous_fst.mul (continuous_snd.comp continuous_snd)).neg continuous_const)))
  refine interior_maximal ?_ ho (show p ∈ S from ⟨hq,hv,hx,hb⟩)
  rintro x ⟨hp,hu,hz,hs⟩
  refine ⟨hp,fun y => ?_⟩
  rw [edge,cover]
  split
  · exact hu.le.trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le))
  · next he =>
      have hy : 2*m < |x.2.1-y| := by
        rw [abs_sub_comm]
        linarith only [le_of_not_gt he,hz,abs_sub_abs_le_abs_sub y x.2.1]
      have hy' := pow_lt_pow_left₀ hy (show 0 ≤ 2*m by positivity) two_ne_zero
      rw [sq_abs] at hy'
      have hg : -x.2.2 < (x.2.1-y)^2 / x.1 := by
        rw [lt_div_iff₀ hp]
        linarith only [hs,hy']
      linarith only [hg]

namespace Margin

variable (d : Margin a m h r)
include d

theorem edge_le : edge a m h ≤ 0 := by
  intro x
  change edge a m h x ≤ (0:ℝ)
  rw [edge]
  split
  · linarith only [d.thick]
  · exact le_rfl

theorem le_edge (x : ℝ) : -(2*h) ≤ edge a m h x := by
  rw [edge]
  split
  · exact le_rfl
  · linarith only [d.thick]

theorem edge_local {x y : ℝ} (hx : edge a m h x < 0) (hy : |x-y| < r*(3*h)) :
    |y| < a+10*m := by
  have hs : |x| < a+7*m := by
    by_contra hn
    simp [edge,hn] at hx
  have hp := mul_lt_of_lt_one_left (show 0 < 3*h by linarith only [d.thick]) d.small
  rw [abs_sub_comm] at hy
  linarith only [hs,hy,hp,d.narrow,abs_sub_abs_le_abs_sub y x]

theorem top_left (hz : 0 < z.im) : tilt d.pos 0 (plane z) ∈ region 0 := by
  refine mem_region_of_bound (M := 0) (fun _ => le_rfl) (mul_pos d.pos hz) ?_
  exact lt_add_of_pos_left _ (div_pos hz d.pos)

theorem bottom_left (hz : z.im < 0) : tilt d.pos 0 (plane z) ∈ opposite 0 := by
  refine mem_region_of_bound (M := 0) (f := -(0 : ℝ → ℝ))
    (fun _ => by simp) (neg_pos.mpr (mul_neg_of_pos_of_neg d.pos hz)) ?_
  change 0 < -(z.im/r+0)
  rw [add_zero]
  exact neg_pos.mpr (div_neg_of_neg_of_pos hz d.pos)

theorem top_right (hx : |z.re| < a+5*m) (hz : 0 < z.im) :
    tilt (inv_pos.mpr d.pos) (-(2*h)) (plane z) ∈ region (edge a m h) := by
  have hr := d.pos
  refine plateau d.gap (mul_pos (inv_pos.mpr hr) hz)
    (lt_add_of_pos_left _ (div_pos hz (inv_pos.mpr hr))) hx ?_
  change -(r⁻¹*z.im*(z.im/r⁻¹ + -(2*h))) < (2*m)^2
  have he : -(r⁻¹*z.im*(z.im/r⁻¹ + -(2*h))) = m^2-(z.im-m)^2 := by
    rw [d.height,div_inv_eq_mul]
    field_simp
    ring
  rw [he]
  linarith only [sq_pos_of_pos d.gap,sq_nonneg (z.im-m)]

theorem bottom_right (hz : z.im < 0) :
    tilt (inv_pos.mpr d.pos) (-(2*h)) (plane z) ∈ opposite (edge a m h) := by
  have hi := inv_pos.mpr d.pos
  refine mem_region_of_bound (M := 2*h) (f := -(edge a m h))
    (fun y => neg_le.mp (d.le_edge y)) (neg_pos.mpr (mul_neg_of_pos_of_neg hi hz)) ?_
  change 2*h < -(z.im/r⁻¹ + -(2*h))
  linarith only [div_neg_of_neg_of_pos hz hi]

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
