module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Move the rectangles along the time axis and compare the ordered expressions across it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Real
open scoped Topology

variable {A B M d w H : ℝ} {z : ℂ}
variable {f g h : ℂ → ℂ}

open Complex (I)
open Metric

theorem Match.shift (m : Match A B d H f g) {q : ℂ} (hq : q.re = 0)
    (hi : |q.im| + 2*d ≤ H) :
    Match A B d (2*d) (fun z => f (z+q)) (fun z => g (z+q)) := by
  have hb (a : ℝ) : MapsTo (fun z => z+q) (box a d (2*d)) (box a d H) := by
    intro z hz
    have hr : (z+q).re = z.re := by simp [hq]
    exact ⟨hr.symm ▸ hz.1,hr.symm ▸ hz.2.1,(abs_add_le z.im q.im).trans
      (by linarith only [hi,hz.2.2])⟩
  have hk (a : ℝ) : MapsTo (fun z => z+q) (core a d (2*d)) (core a d H) := by
    intro z hz
    have hr : (z+q).re = z.re := by simp [hq]
    exact ⟨hr.symm ▸ hz.1,hr.symm ▸ hz.2.1,(abs_add_le z.im q.im).trans_lt
      (by linarith only [hi,hz.2.2])⟩
  have hd : Differentiable ℂ (fun z : ℂ => z+q) := by fun_prop
  exact ⟨m.pos,m.nonneg,m.width,le_rfl,m.scale,
    m.continuous.comp hd.continuous.continuousOn (hb _),
    m.holomorphic.comp hd.differentiableOn (hk _),fun z hz => m.growth _ (hb _ hz),
    m.cont.comp hd.continuous.continuousOn (hb _),m.hol.comp hd.differentiableOn (hk _),
    fun z hz => m.bound _ (hb _ hz),fun z hz he => m.edge _ (hb _ hz) (by simp [hq,he])⟩

theorem Match.swap (m : Match A B d H f g) :
    Match A B d H (fun z => f (- -z)) g := by simpa

theorem Match.offset (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h)
    {x : ℝ} (hx : 0 ≤ x) (hd : x ≤ d) {q : ℂ} (hq : q.re = 0) (hi : |q.im|+2*d ≤ H) :
    ‖f (x+q) - g (x+q)‖ ≤ 10*B * exp (-(A*(d*x))) := by
  have hn := n.shift (q := -q) (by simp [hq]) (by simpa)
  have he (z : ℂ) : -(z + -q) = -z + q := by simp [add_comm]
  simp only [he] at hn
  exact (m.shift hq hi).real hn hx hd

theorem Match.right (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h)
    (hx : 0 ≤ z.re) (hd : z.re ≤ d) (hy : |z.im| + 2*d ≤ H) : ‖f z‖ ≤ 11*B := by
  have he := m.offset n hx hd (q := (z.im:ℂ)*I) (by simp) (by simpa)
  rw [Complex.re_add_im] at he
  have hd' := m.width
  have hB := m.nonneg
  have hA := m.pos
  have hi := m.bound z ⟨hx,hd,by linarith⟩
  have h₁ := mul_le_of_le_one_right (show 0 ≤ 10*B by positivity)
    (show exp (-(A*(d*z.re))) ≤ 1 by rw [exp_le_one_iff]; exact neg_nonpos.mpr (by positivity))
  linarith only [he,hi,h₁,norm_sub_norm_le (f z) (g z)]

theorem Match.interior (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h)
    (hx : |z.re| ≤ d) (hy : |z.im| + 2*d ≤ H) : ‖f z‖ ≤ 11*B := by
  rcases le_total 0 z.re with he|he
  · exact m.right n he (le_of_abs_le hx) hy
  have hh := n.right m.swap (z := -z) (by simp [he]) (by rw [Complex.neg_re]; linarith only [(abs_le.mp hx).1])
    (by simpa)
  simpa using hh

theorem Match.bridge (m : Match A B d H f g) (n : Match A B d H (fun z => f (-z)) h)
    {a u : ℝ} (hu : |u| + 3*d ≤ H) (ha : 0 ≤ a) (had : a < d) :
    ‖g ((a:ℂ) + u*I) - h ((a:ℂ) + -((u:ℂ)*I))‖ ≤
      (4*(11*B)/d)*a + 2*(10*B * exp (-(A*(d*a)))) := by
  have hd := m.width
  have hB := m.nonneg
  let q : ℂ := (u:ℂ)*I
  have hq : q.re = 0 := by simp [q]
  have hi : q.im = u := by simp [q]
  have hdiag (z : ℂ) (hz : z ∈ closedBall q d) :
      |z.re| ≤ d ∧ |z.im| + 2*d ≤ H := by
    rw [mem_closedBall,dist_eq_norm] at hz
    have hr := (Complex.abs_re_le_norm (z-q)).trans hz
    have him := (Complex.abs_im_le_norm (z-q)).trans hz
    rw [Complex.sub_re,hq,sub_zero] at hr
    rw [Complex.sub_im,hi] at him
    exact ⟨hr,by linarith only [hu,him,abs_sub_abs_le_abs_sub z.im u]⟩
  have hc : closedBall q d ⊆ box (-d) d H := by
    intro z hz
    obtain ⟨hx,hy⟩ := hdiag z hz
    exact ⟨(abs_le.mp hx).1,(abs_le.mp hx).2,by linarith⟩
  have hf : ball q d ⊆ core (-d) d H := by
    intro z hz
    have hy := (hdiag z (ball_subset_closedBall hz)).2
    rw [mem_ball,dist_eq_norm] at hz
    have hr := (Complex.abs_re_le_norm (z-q)).trans_lt hz
    rw [Complex.sub_re,hq,sub_zero] at hr
    exact ⟨(abs_lt.mp hr).1,(abs_lt.mp hr).2,by linarith⟩
  have hl := central_lipschitz (u := u) hd (show 0 ≤ 11*B by positivity)
    (m.continuous.mono hc) (m.holomorphic.mono hf)
    (fun z hz => m.interior n (hdiag z hz).1 (hdiag z hz).2) ha had
  have hq' : |q.im| + 2*d ≤ H := by rw [hi]; linarith
  have hp := m.offset n ha had.le hq hq'
  have hm := n.offset m.swap ha had.le (q := -q) (by simp [hq]) (by simpa)
  rw [show -((a:ℂ) + -q) = -(a:ℂ) + q by simp [add_comm]] at hm
  rw [norm_sub_rev] at hp
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (g (a+q)) (f (a+q)) (h (a + -q))
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (f (a+q)) (f (-(a:ℂ)+q)) (h (a + -q))
  change ‖g ((a:ℂ) + q) - h ((a:ℂ) + -q)‖ ≤ _
  change ‖f ((a:ℂ) + q) - f (-(a:ℂ) + q)‖ ≤ _ at hl
  linarith only [hl,hp,hm,h₁,h₂]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
