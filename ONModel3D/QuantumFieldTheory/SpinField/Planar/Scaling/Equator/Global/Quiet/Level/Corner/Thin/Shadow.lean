module

public import UniqueCFT.Geometry.Pulse.Tilt
public import UniqueCFT.Geometry.Pulse.NotchBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two spacelike planes used to approach a thin layer. A test
separated in the horizontal coordinate stays separated on either plane.
The moving layer projects into a narrow strip on the second plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin

open Metric Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (tilt plane shadow time position)

/-- A plane window with arbitrary upper and lower endpoints. -/
def strip (a l u : ℝ) : Set ℂ := {z | |z.re| < a ∧ l < z.im ∧ z.im < u}

/-- The two outer components beyond a horizontal margin. -/
def ends (a : ℝ) : Set ℂ := {z | a < |z.re|}

theorem strip_open (a l u : ℝ) : IsOpen (strip a l u) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem ends_open (a : ℝ) : IsOpen (ends a) :=
  isOpen_lt continuous_const Complex.continuous_re.abs

/-- The height h has tilt ratio r = h/m. The horizontal margin is measured
in units of m. -/
structure Margin (a m h r : ℝ) : Prop where
  width : 0 < a
  gap : 0 < m
  pos : 0 < r
  small : r < 1
  height : h = r*m

variable {a m h r : ℝ} {z y : ℂ}

namespace Margin

variable (d : Margin a m h r)

include d

theorem thick : 0 < h := d.height.symm ▸ mul_pos d.pos d.gap

theorem narrow : h < m := d.height.trans_lt (mul_lt_of_lt_one_left d.gap d.small)

theorem size : r*(3*h) < a+5*m := by
  have hh := mul_lt_of_lt_one_left (mul_pos (by norm_num : (0:ℝ) < 3) d.thick) d.small
  linarith only [hh,d.narrow,d.gap,d.width]

private theorem first_bound (hy : |y.im| < h) :
    |y.im/r| < m ∧ |r*(y.im-0)| < m := by
  rw [abs_div,abs_of_pos d.pos,sub_zero,abs_mul,abs_of_pos d.pos]
  refine ⟨(div_lt_iff₀ d.pos).mpr (hy.trans_eq ?_),?_⟩
  · rw [d.height,mul_comm]
  · exact (mul_lt_mul_of_pos_left (hy.trans d.narrow) d.pos).trans (d.height.symm.trans_lt d.narrow)

private theorem second_bound (hy : |y.im| < h) :
    |y.im/r⁻¹| < r*(3*h) ∧ 0 < r⁻¹*(y.im - -(2*h)) ∧ r⁻¹*(y.im - -(2*h)) < 3*m := by
  have hp := d.thick
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hy
  rw [div_inv_eq_mul,abs_mul,abs_of_pos d.pos,mul_comm |y.im|]
  refine ⟨mul_lt_mul_of_pos_left (by linarith only [hy,hp]) d.pos,
    mul_pos (inv_pos.mpr d.pos) (by linarith only [hp,h₁]),?_⟩
  rw [inv_mul_lt_iff₀ d.pos]
  linarith only [h₂,d.height]

omit d in
private theorem projected {p : Point} (hz : z ∈ shadow p)
    (hq : |p.1| < m) (hv : |p.2.2| < 3*m) :
    |z.re-p.2.1| < 2*m ∧
      (∀ l u : ℝ, l < p.1 → l < p.2.2 → p.1 < u → p.2.2 < u → l < z.im ∧ z.im < u) := by
  rw [shadow,mem_closedBall,dist_eq_norm] at hz
  have hx := (Complex.abs_re_le_norm _).trans hz
  have hy := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re,Complex.sub_im,time,position] at hx hy
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hq
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hv
  have hi : |(p.2.2-p.1)/2| < 2*m := by
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  refine ⟨hx.trans_lt hi,fun l u hl hl' hu hu' => ?_⟩
  obtain ⟨h₅,h₆⟩ := abs_le.mp hy
  rcases le_total p.1 p.2.2 with h | h
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) zero_le_two)] at h₅ h₆
    constructor <;> linarith only [h₅,h₆,hl,hu']
  · rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) zero_le_two)] at h₅ h₆
    constructor <;> linarith only [h₅,h₆,hl',hu]

private theorem project_second (hy : |y.im| < h)
    (hz : z ∈ shadow ((tilt (inv_pos.mpr d.pos) (-(2*h))).symm (plane y))) :
    |z.re-y.re| < 2*m ∧ -(r*(3*h)) < z.im ∧ z.im < a+5*m := by
  have hm := d.gap
  obtain ⟨hp,hq,hv⟩ := d.second_bound hy
  have hs : |y.im/r⁻¹| < m := by
    rw [div_inv_eq_mul,abs_mul,abs_of_pos d.pos,mul_comm]
    exact (mul_lt_mul_of_pos_left (hy.trans d.narrow) d.pos).trans (d.height.symm.trans_lt d.narrow)
  have ht := projected hz hs (by change |r⁻¹*(y.im - -(2*h))| < _; rwa [abs_of_pos hq])
  refine ⟨ht.1,ht.2 _ _ (abs_lt.mp hp).1 ?_ ?_ ?_⟩
  · exact (neg_lt_zero.mpr (lt_of_le_of_lt (abs_nonneg _) hp)).trans hq
  · exact (abs_lt.mp hs).2.trans (by linarith only [hm,d.width])
  · exact hv.trans (by linarith only [hm,d.width])

theorem project_near (hy : y ∈ strip a (-h) 0)
    (hz : z ∈ shadow ((tilt (inv_pos.mpr d.pos) (-(2*h))).symm (plane y))) :
    z ∈ strip (a+3*m) (-(r*(3*h))) (a+5*m) := by
  have hy' : |y.im| < h := abs_lt.mpr ⟨hy.2.1,hy.2.2.trans d.thick⟩
  obtain ⟨hx,hu⟩ := d.project_second hy' hz
  have h := abs_sub_abs_le_abs_sub z.re y.re
  refine ⟨?_,hu⟩
  linarith only [h,hx,d.gap,hy.1]

theorem project_left (hy : |y.im| < h) (hx : a+16*m < |y.re|)
    (hz : z ∈ shadow ((tilt d.pos 0).symm (plane y))) : z ∈ ends (a+12*m) := by
  have hs := d.first_bound hy
  have hp : |r*(y.im-0)| < 3*m := hs.2.trans (by linarith only [d.gap])
  have ht : |z.re-y.re| < 2*m := (projected hz hs.1 hp).1
  change a+12*m < |z.re|
  rw [abs_sub_comm] at ht
  linarith only [ht,hx,abs_sub_abs_le_abs_sub y.re z.re,d.gap]

theorem project_right (hy : |y.im| < h) (hx : a+16*m < |y.re|)
    (hz : z ∈ shadow ((tilt (inv_pos.mpr d.pos) (-(2*h))).symm (plane y))) :
    z ∈ ends (a+5*m) := by
  have ht := (d.project_second hy hz).1
  change a+5*m < |z.re|
  rw [abs_sub_comm] at ht
  linarith only [ht,hx,abs_sub_abs_le_abs_sub y.re z.re,d.gap]

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Thin
