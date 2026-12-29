module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Cap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The height partition into caps and crossing neighborhoods also
works for a Lipschitz slit. The endpoints control the disk boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit

open Arm.Opening.Guard (spot Flat spot_le le_spot covered knot crossing im_le)

variable {f : Curve} {ω : Circle × ℂ} {r a κ w : ℝ} {P : Finset Site}

private theorem abs_add_add_le (x y z : ℝ) : |x+y+z| ≤ |x|+|y|+|z| :=
  (abs_add_le (x+y) z).trans (add_le_add_left (abs_add_le x y) _)

private theorem displaced_horizontal (f : Curve) (hr : 0 < r) (z q : ℂ) :
    |z.re - f.line r z.im| ≤ |z.re-q.re| + |q.re - f.line r q.im| + |z.im-q.im|/4 := by
  calc
    _ = |(z.re-q.re)+(q.re-f.line r q.im)+(f.line r q.im-f.line r z.im)| := by congr 1; ring
    _ ≤ _ := (abs_add_add_le ..).trans (by
      rw [abs_sub_comm (f.line r q.im)]
      exact add_le_add_right (f.line_lip hr z.im q.im) _)

private theorem horizontal_gap (f : Curve) (hr : 0 < r) (z q : ℂ) :
    |z.re-q.re| ≤ |z.re-f.line r z.im| + |q.re-f.line r q.im| + |z.im-q.im|/4 := by
  have h :
      |z.re-q.re| ≤ |z.re-f.line r z.im| + |f.line r z.im-f.line r q.im| +
        |q.re-f.line r q.im| := by
    rw [show z.re-q.re = (z.re-f.line r z.im)+(f.line r z.im-f.line r q.im)+
      (f.line r q.im-q.re) by ring, abs_sub_comm q.re (f.line r q.im)]
    exact abs_add_add_le ..
  exact h.trans (by linarith only [f.line_lip hr z.im q.im])

theorem covered_room (hr : 0 < r) (hκ : 0 < κ) (hw : w ≤ κ/8)
    (hp : ∀ x ∈ P, spot ω x ∈ Column f w r) {x y : Site} (hy : y ∈ covered ω r a κ P)
    (hxy : ‖x-y‖ ≤ κ/8*r) :
    ‖spot ω x‖ < r ∧ r - a*r < |(spot ω x).im| ∧ |(spot ω x).im| ≤ 2*r := by
  obtain ⟨hy,hlo,hhi⟩ := Finset.mem_filter.mp hy
  let z := spot ω x
  let q := spot ω y
  have hIm : |z.im-q.im| ≤ 2 * ‖x-y‖ := im_le ω x y
  have hRe : |z.re-q.re| ≤ 2 * ‖x-y‖ := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (spot_le ω x y)
  have hIm₀ := abs_sub_abs_le_abs_sub z.im q.im
  have hIm₁ := abs_sub_abs_le_abs_sub q.im z.im
  rw [abs_sub_comm q.im z.im] at hIm₁
  have hκr := mul_pos hκ hr
  have hheight : |z.im| ≤ (1-3*κ/4)*r := by
    change |q.im| ≤ _ at hhi
    linarith only [hhi,hIm,hIm₀,hxy]
  have hheight' : |z.im| ≤ r := hheight.trans (by linarith only [hκr])
  have hLine := f.line_end hr z.im
  rw [abs_sub_comm |z.im| r,abs_of_nonneg (sub_nonneg.mpr hheight')] at hLine
  have hWidth : |q.re-f.line r q.im| ≤ w*r := (hp y hy).1
  have hδ := mul_le_mul_of_nonneg_right hw hr.le
  have hShift : |z.re-f.line r z.im| ≤ (7*κ/16)*r :=
    (displaced_horizontal f hr z q).trans (by linarith only [hRe,hIm,hxy,hWidth,hδ])
  have hRe₀ := abs_sub_abs_le_abs_sub z.re (f.line r z.im)
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans_lt ?_,?_,?_⟩
  · linarith only [hShift,hRe₀,hLine,hheight,hκr]
  · change _ ≤ |q.im| at hlo
    change r-a*r < |z.im|
    linarith only [hlo,hIm,hIm₁,hxy,hκr]
  · exact hheight'.trans (by linarith only [hr])

theorem knot_room (hr : 0 < r) (hw : w ≤ κ/2) (hp : ∀ x ∈ P, spot ω x ∈ Column f w r)
    (hP : Flat P) {k : Fin 4} {x y : Site} (hx : x ∈ knot ω r a κ P k)
    (hy : y ∈ knot ω r a κ P k) : ‖x-y‖ ≤ 4*κ*r := by
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := Finset.mem_filter.mp hy
  let z := spot ω x
  let q := spot ω y
  have hIm := abs_sub_le z.im (crossing a k*r) q.im
  rw [abs_sub_comm (crossing a k*r) q.im] at hIm
  have hx₀ : |z.re-f.line r z.im| ≤ w*r := (hp x hx).1
  have hy₀ : |q.re-f.line r q.im| ≤ w*r := (hp y hy).1
  have hRe := horizontal_gap f hr z q
  have hw' := mul_le_mul_of_nonneg_right hw hr.le
  change |z.im-crossing a k*r| < κ*r at hx'
  change |q.im-crossing a k*r| < κ*r at hy'
  have hκr : 0 ≤ κ*r := (abs_nonneg _).trans hx'.le
  refine (le_spot ω ((hP x hx).trans (hP y hy).symm)).trans ?_
  refine (Complex.norm_le_abs_re_add_abs_im (z-q)).trans ?_
  rw [Complex.sub_re,Complex.sub_im]
  linarith only [hIm,hRe,hx',hy',hx₀,hy₀,hw',hκr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Slit
end
