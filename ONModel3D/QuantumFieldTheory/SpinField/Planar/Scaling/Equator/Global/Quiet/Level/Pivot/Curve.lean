module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! In pivot coordinates the support circles have a common vertical
linear coefficient. The near root is continuous for all horizontal
arguments, even outside the small chart where it represents the edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set

structure Curve where
  q : ℝ
  p : ℝ
  u : ℝ

namespace Curve

variable (c : Curve)

def value (x : ℝ) := c.u + c.p*x + c.q*x^2
def height (x : ℝ) := 2*c.value x / (1+√(1-4*c.q*c.value x))
def lower := {z : ℂ | 0 < c.q*‖z‖^2 + c.p*z.re + c.u - z.im}

structure Good (r : ℝ) : Prop where
  scale : r ∈ Ioc (0:ℝ) (1/10^22)
  curvature : |c.q| ≤ 100
  tilt : |c.p| ≤ 1/10^18
  offset : |c.u| ≤ r/100
  curved : c.q ≠ 0

theorem continuous_height : Continuous c.height := by
  unfold height value
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

variable {c} {x y r : ℝ} {z : ℂ} (h : c.Good r)
include h

theorem Good.value_bound (hx : |x| ≤ 2*r) : |c.value x| ≤ r/10 := by
  have hi := mul_le_mul h.tilt hx (abs_nonneg x) (by norm_num)
  have hh := mul_le_mul_of_nonneg_right h.curvature (sq_nonneg x)
  have hu := mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left h.scale.2 zero_le_two))
    (abs_nonneg x) (by linarith only [h.scale.1])
  rw [← sq,sq_abs] at hu
  unfold value
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg x)]
  linarith only [hi,hh,hu,h.offset,h.scale.1]

theorem Good.root (hx : |x| ≤ 2*r) :
    c.q*(x^2+(c.height x)^2) + c.p*x + c.u = c.height x := by
  let v := c.value x
  let s := √(1-4*c.q*v)
  have hi : 0 ≤ 1-4*c.q*v := by
    have hh := mul_le_mul h.curvature (h.value_bound hx) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    change 0 ≤ 1-4*c.q*c.value x
    linarith only [(abs_le.mp hh).2,h.scale.2]
  have hs : s^2 = 1-4*c.q*v := Real.sq_sqrt hi
  have he : 0 < 1+s := by unfold s; positivity
  have hh : c.height x * (1+s) = 2*v := div_mul_cancel₀ _ he.ne'
  have hk : c.q*(c.height x)^2 + v = c.height x := by
    apply mul_right_cancel₀ (pow_ne_zero 2 he.ne')
    linear_combination (c.q*(c.height x*(1+s)+2*v)-(1+s))*hh + v*hs
  unfold v value at hk
  linarith only [hk]

theorem Good.height_bound (hx : |x| ≤ 2*r) : |c.height x| ≤ r/5 := by
  unfold height
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < 1+√(1-4*c.q*c.value x)),div_le_iff₀ (by positivity)]
  linarith only [h.value_bound hx,mul_nonneg h.scale.1.le (sqrt_nonneg (1-4*c.q*c.value x))]

theorem Good.iff_height (hx : |z.re| ≤ 2*r) (hy : |z.im| ≤ 2*r) :
    z ∈ c.lower ↔ z.im < c.height z.re := by
  have hp : 0 < 1-c.q*(z.im+c.height z.re) := by
    have hh := mul_le_mul h.curvature ((abs_add_le _ _).trans
      (add_le_add hy (h.height_bound hx))) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hh
    linarith only [(abs_le.mp hh).2,h.scale.2]
  have he : c.q*‖z‖^2 + c.p*z.re + c.u - z.im =
      (c.height z.re-z.im)*(1-c.q*(z.im+c.height z.re)) := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linear_combination h.root hx
  change 0 < c.q*‖z‖^2 + c.p*z.re + c.u - z.im ↔ _
  rw [he,mul_pos_iff_of_pos_right hp,sub_pos]

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end

/-! Project pairwise intersections onto the horizontal axis. Coincident
supports need no marks. Parallel translates with equal quadratic
coefficient contribute at most one mark. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set

namespace Curve

private theorem two_marks {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    ∃ J : Finset ℝ, J.card ≤ 2 ∧ ∀ x : ℝ, a*x^2+b*x+c = 0 → x ∈ J := by
  classical
  let s := √(b^2-4*a*c)
  refine ⟨{(s-b)/(2*a),(-s-b)/(2*a)},?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  intro x hx
  have hi : (2*a*x+b)^2 = b^2-4*a*c := by linear_combination 4*a*hx
  have he : (2*a*x+b)^2 = s^2 :=
    hi.trans (Real.sq_sqrt (hi ▸ sq_nonneg (2*a*x+b))).symm
  rw [Finset.mem_insert,Finset.mem_singleton,eq_div_iff (by positivity),
    eq_div_iff (by positivity)]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).imp (fun h => by linarith only [h])
    (fun h => by linarith only [h])

variable {c d : Curve} {r : ℝ}

theorem Good.marks (h : c.Good r) (k : d.Good r) :
    ∃ J : Finset ℝ, J.card ≤ 2 ∧ ∀ x : ℝ, |x| ≤ 2*r →
      c.height x = d.height x → c = d ∨ x ∈ J := by
  classical
  have both (x : ℝ) (hx : |x| ≤ 2*r) (he : c.height x = d.height x) :
      d.q*(x^2+(c.height x)^2) + d.p*x + d.u = c.height x := by
    rw [he]
    exact k.root hx
  by_cases hq : c.q = d.q
  · refine ⟨{(d.u-c.u)/(c.p-d.p)},by simp,?_⟩
    intro x hx he
    have hh := h.root hx
    rw [hq] at hh
    have hi : (c.p-d.p)*x = d.u-c.u := by linear_combination hh - both x hx he
    by_cases hp : c.p = d.p
    · rw [hp,sub_self,zero_mul] at hi
      have hu := sub_eq_zero.mp hi.symm
      left
      cases c
      cases d
      simp only [Curve.mk.injEq]
      exact ⟨hq,hp,hu.symm⟩
    right
    rw [Finset.mem_singleton,eq_div_iff (sub_ne_zero.mpr hp),mul_comm]
    exact hi
  let m := (c.q*d.p-d.q*c.p)/(c.q-d.q)
  let n := (c.q*d.u-d.q*c.u)/(c.q-d.q)
  have ha : c.q*(1+m^2) ≠ 0 := mul_ne_zero h.curved (by positivity)
  obtain ⟨J,hJ,hj⟩ := two_marks ha (2*c.q*m*n+c.p-m) (c.q*n^2+c.u-n)
  refine ⟨J,hJ,fun x hx he => .inr (hj x ?_)⟩
  have hh : c.height x = m*x+n := by
    unfold m n
    have hn := sub_ne_zero.mpr hq
    apply mul_right_cancel₀ hn
    rw [add_mul,mul_right_comm _ x,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
    linear_combination d.q*(h.root hx) - c.q*(both x hx he)
  have hi := h.root hx
  rw [hh] at hi
  linear_combination hi

end Curve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
