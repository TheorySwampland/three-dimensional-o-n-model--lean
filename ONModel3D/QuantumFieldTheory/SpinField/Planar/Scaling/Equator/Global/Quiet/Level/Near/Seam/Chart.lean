module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Charge.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Change
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the apparent singularity from differentiating the
transition function. On a nonnegative radius the corrected face
is the product of z and a smooth function of (r, c z, z/s).
The third coordinate can be truncated at three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam

open Critical.Interaction (radius)
open Real Set Filter
open Radial (factor z u w den)
open Split (face smoothPart)
open Collar (shape)
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

variable {d c κ s t y r r' K : ℝ} {f : ℝ → ℝ}

def gate (y : ℝ) := smoothTransition (2-y)
def power (d t : ℝ) := (1-t)^(-d)

def chart (d : ℝ) (p : ℝ × ℝ × ℝ) :=
  let r := p.1
  let t := p.2.1
  let y := p.2.2
  let g := power d t
  factor (d-1) r / 4 * ((2-d*u r) * (1+gate y*(g-1)) -
    u r^2/(1+u r) * (y*deriv gate y*(g-1) + gate y*(d*t*g/(1-t))))

theorem gate_smooth : ContDiff ℝ ∞ gate :=
  smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem gate_zero (hy : 2 < y) : gate y = 0 ∧ deriv gate y = 0 := by
  have he : gate =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hy] with x hx
    exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx.le)
  exact ⟨he.eq_of_nhds,he.deriv_eq.trans (deriv_const _ _)⟩

theorem chart_trunc (d r t y : ℝ) : chart d (r,t,min 3 y) = chart d (r,t,y) := by
  rcases le_total y 3 with h|h
  · rw [min_eq_right h]
  have hy := gate_zero (by linarith only [h] : 2 < y)
  have h₃ := gate_zero (by norm_num : (2:ℝ) < 3)
  simp only [min_eq_left h,chart,hy.1,hy.2,h₃.1,h₃.2,mul_zero,zero_mul]

theorem chart_far (hy : 3 ≤ y) (d r t : ℝ) : chart d (r,t,y) = chart d (r,0,0) := by
  have hz := gate_zero (by linarith only [hy] : 2 < y)
  simp [chart,hz.1,hz.2,power]

theorem fixed (d r y : ℝ) : chart d (r,0,y) = chart d (r,0,0) := by
  simp [chart,power]

theorem expand (hr : 0 ≤ r)
    (hv : f (z r) = 1+gate y*(power d t-1))
    (hg : z r*deriv f (z r) =
      y*deriv gate y*(power d t-1) + gate y*(d*t*power d t/(1-t))) :
    smoothPart d f r = z r * chart d (r,t,y) := by
  have hu : 0 ≤ u r := mul_nonneg hr (Radial.w_pos _).le
  have he : u r - 1 = -(z r^2)/(1+u r) := by
    rw [eq_div_iff (by positivity : 1+u r ≠ 0)]
    nlinarith only [Radial.circle r]
  simp only [smoothPart,chart,← hg,hv,he]
  ring

theorem cap_eq (hc : |c| < 1) (hr : 0 ≤ r) (d : ℝ) :
    smoothPart d (cap d c) r = z r * chart d (r,-c*z r,0) := by
  have hg : gate 0 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have he : 1- -c*z r = 1+c*z r := by ring
  have hp : power d (-c*z r) = cap d c (z r) := by rw [power,he,cap]
  apply expand hr
  · rw [hg,hp]; ring
  rw [Charge.cap_deriv _ hc (Radial.z_abs _),hp,hg,he]
  ring

theorem shape_eq (hc : |c| < 1) (hr : 0 ≤ r) (d s : ℝ) :
    smoothPart d (shape d c s) r = z r * chart d (r,c*z r,min 3 (z r/s)) := by
  rw [chart_trunc]
  have he : shape d c s = fun t => 1+gate (t/s)*(cap d (-c) t-1) := by
    funext t
    simp only [shape,reverse,bridge,cut,gate,cap,neg_div,neg_mul,mul_neg,sub_eq_add_neg]
  have h₀ : |-c| < 1 := (abs_neg _).trans_lt hc
  have hp : power d (c*z r) = cap d (-c) (z r) := by simp [power,cap,sub_eq_add_neg]
  apply expand hr
  · rw [he,hp]
  let x := z r
  have hg := (gate_smooth.differentiable (by simp) (x/s)).hasDerivAt
  have h₁ := ((hg.comp x ((hasDerivAt_id' x).div_const s)).mul
    (((Radial.regular_cap h₀ d).derivative (Radial.z_abs r)).sub_const 1)).const_add 1
  rw [he,hp]
  erw [h₁.deriv,Charge.cap_deriv _ h₀ (Radial.z_abs _)]
  simp only [Function.comp_apply,neg_mul,sub_eq_add_neg,x]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Seam
end
