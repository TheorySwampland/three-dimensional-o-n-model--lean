module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Turn.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Curve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A straight support in the chart of a great circle passes
through its origin. Intersection with a curved support contributes
at most two junctions, as for two distinct circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn

open Real Set Pivot

structure Support (c : Curve) (r : ℝ) : Prop where
  scale : r ∈ Ioc (0:ℝ) (1/10^22)
  curvature : |c.q| ≤ 100
  tilt : |c.p| ≤ 1/10^18
  offset : |c.u| ≤ r/100
  straight : c.q = 0 → c.u = 0

namespace Support

variable {c d : Curve} {r x : ℝ} {z : ℂ}

theorem round (h : Turn.Support c r) (hq : c.q ≠ 0) : c.Good r :=
  ⟨h.scale,h.curvature,h.tilt,h.offset,hq⟩

theorem linear (h : Turn.Support c r) (hq : c.q = 0) :
    z ∈ c.lower ↔ z.im < c.p*z.re := by
  simp only [Curve.lower,mem_ofPred_eq,hq,h.straight hq,zero_mul,zero_add,add_zero,sub_pos]

theorem side (h : Turn.Support c r) : OnSide c.lower univ r (1/10^18) := by
  by_cases hq : c.q = 0
  · exact .inr ⟨c.p,h.tilt,fun _ _ => h.linear hq⟩
  exact .inl (h.round hq).circular

theorem height (h : Turn.Support c r) (hq : c.q = 0) (x : ℝ) : c.height x = c.p*x := by
  simp only [Curve.height,Curve.value,hq,h.straight hq,zero_mul,mul_zero,sub_zero,zero_add,
    add_zero,sqrt_one]
  ring

theorem iff_height (h : Turn.Support c r) (hx : |z.re| ≤ 2*r) (hy : |z.im| ≤ 2*r) :
    z ∈ c.lower ↔ z.im < c.height z.re := by
  by_cases hq : c.q = 0
  · rw [h.linear hq,h.height hq]
  exact (h.round hq).iff_height hx hy

theorem levels (h : Turn.Support c r) (hq : c.q = 0) (k : Turn.Support d r) :
    ∃ J : Finset ℝ, J.card ≤ 2 ∧ ∀ x : ℝ, |x| ≤ 2*r →
      c.height x = d.height x → c = d ∨ x ∈ J := by
  classical
  by_cases hd : d.q = 0
  · refine ⟨{0},by simp,?_⟩
    intro x _ he
    rw [h.height hq,k.height hd] at he
    by_cases hx : x = 0
    · exact .inr (Finset.mem_singleton.mpr hx)
    have hp := mul_right_cancel₀ hx he
    have hu := (h.straight hq).trans (k.straight hd).symm
    left
    cases c
    cases d
    simp only [Curve.mk.injEq]
    exact ⟨hq.trans hd.symm,hp,hu⟩
  have hn : d.q*(1+c.p^2) ≠ 0 := mul_ne_zero hd (by positivity)
  obtain ⟨J,hJ,hj⟩ := Curve.two_marks hn (d.p-c.p) d.u
  refine ⟨J,hJ,fun x hx he => .inr (hj x ?_)⟩
  have hh := (k.round hd).root hx
  rw [← he,h.height hq] at hh
  linear_combination hh

theorem marks (h : Turn.Support c r) (k : Turn.Support d r) :
    ∃ J : Finset ℝ, J.card ≤ 2 ∧ ∀ x : ℝ, |x| ≤ 2*r →
      c.height x = d.height x → c = d ∨ x ∈ J := by
  by_cases hc : c.q = 0
  · exact h.levels hc k
  by_cases hd : d.q = 0
  · obtain ⟨J,hJ,hj⟩ := k.levels hd h
    exact ⟨J,hJ,fun x hx he => (hj x hx he.symm).imp Eq.symm id⟩
  exact (h.round hc).marks (k.round hd)

end Support

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit.Turn
end
