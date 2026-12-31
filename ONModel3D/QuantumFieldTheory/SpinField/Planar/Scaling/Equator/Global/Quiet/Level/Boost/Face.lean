module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Shadow
public import UniqueCFT.Geometry.Pulse.Frame
public import UniqueCFT.Geometry.Pulse.FlatChannel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Take the stereographic pole on the tangent axis. Both tilted
spheres then become ordinary Lorentz planes. Their relative shear
has no translation term, so radial source cutoffs remain invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

def box (c a l s : ℝ) := {z : ℂ | |z.re-c| < a ∧ l < z.im ∧ z.im < s}

def far (c a : ℝ) := {z : ℂ | a < |z.re-c|}

def edge (c a h : ℝ) := {z : ℂ | |z.re-c| < a ∧ z.im < h}

theorem box_open (c a l s : ℝ) : IsOpen (box c a l s) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

theorem box_bounded (c a l s : ℝ) : Bornology.IsBounded (box c a l s) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨a+|c|+|l|+|s|,fun z hz => ?_⟩
  have hu : |z.im| ≤ |l|+|s| := abs_le.mpr
    ⟨by linarith only [hz.2.1,neg_le_abs l,abs_nonneg s],
      by linarith only [hz.2.2,le_abs_self s,abs_nonneg l]⟩
  linarith only [Complex.norm_le_abs_re_add_abs_im z,hz.1,hu,abs_sub_abs_le_abs_sub z.re c]

theorem far_open (c a : ℝ) : IsOpen (far c a) :=
  isOpen_lt continuous_const (Complex.continuous_re.sub continuous_const).abs

theorem edge_open (c a h : ℝ) : IsOpen (edge c a h) :=
  (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
    (isOpen_lt Complex.continuous_im continuous_const)

def first (u : ℝ) := boost u⁻¹
def second (u h : ℝ) (p : Point) := nullMove 0 h 0 (boost u p)
def change (u h : ℝ) (p : Point) := boost u (second u h p)
def back (u h : ℝ) (p : Point) := first u (nullMove 0 (-h) 0 p)

theorem first_eq (u : ℝ) (p : Point) :
    first u p = (u*p.1,p.2.1,p.2.2/u) := by
  simp only [first,boost,inv_inv,div_eq_inv_mul,mul_comm]

theorem second_eq (u h : ℝ) (p : Point) :
    second u h p = (p.1/u,p.2.1-h*(p.1/u),u*p.2.2+2*h*p.2.1-h^2*(p.1/u)) := by
  simp [second,nullMove,boost]

theorem back_eq (u h : ℝ) (p : Point) :
    back u h p = (u*p.1,p.2.1+h*p.1,(p.2.2-2*h*p.2.1-h^2*p.1)/u) := by
  rw [back,first_eq]
  simp [nullMove,sub_eq_add_neg]

theorem change_eq (u h : ℝ) (p : Point) :
    change u h p = ((p.1/u)/u,p.2.1-h*(p.1/u),u*(u*p.2.2+2*h*p.2.1-h^2*(p.1/u))) := by
  rw [change,second_eq]
  rfl

structure Scale (c a r u h : ℝ) : Prop where
  center : c ∈ Icc (3/2:ℝ) (5/2)
  radius : a ∈ Ioc (0:ℝ) (1/8)
  margin : r ∈ Ioc (0:ℝ) (1/1000000)
  tilt : u ∈ Ioc (0:ℝ) (1/100)
  relation : h = u*r

namespace Scale

variable (d : Scale c a r u h)
include d

theorem pos : 0 < h := d.relation.symm ▸ mul_pos d.tilt.1 d.margin.1

theorem thin : h < r :=
  d.relation.trans_lt (mul_lt_of_lt_one_left d.margin.1 (d.tilt.2.trans_lt (by norm_num)))

theorem inside (hx : |x.re-c| < a+10000*r) : x.re ∈ Icc (1:ℝ) 3 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hx
  exact ⟨by linarith only [d.center.1,d.radius.2,d.margin.2,hl],
    by linarith only [d.center.2,d.radius.2,d.margin.2,hu]⟩

theorem scaled : h/u = r := by rw [d.relation,mul_div_cancel_left₀ _ d.tilt.1.ne']

theorem drift (x : ℝ) : h*(x/u) = r*x := by rw [← mul_div_assoc,mul_div_right_comm,d.scaled]

theorem slack (x : ℝ) : h^2*(x/u) = h*(r*x) := by rw [← d.drift x,sq,mul_assoc]

theorem lip : 0 < u - h*r := by
  rw [d.relation,mul_assoc,← sq]
  exact sub_pos.mpr (mul_lt_of_lt_one_right d.tilt.1
    (by linarith only [pow_le_pow_left₀ d.margin.1.le d.margin.2 2]))

theorem cost : 16*u*h < r := by
  have hu : 16*u < 1 := by linarith only [d.tilt.2]
  exact (mul_lt_of_lt_one_left d.pos hu).trans d.thin

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
