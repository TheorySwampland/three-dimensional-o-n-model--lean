module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first expansion has near derivatives, far derivatives,
and selected microscopic weights. Allocate the same small parameter
to all three. Keep one factor for each occupied cell and a geometric
factor for each operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)

def multiplier := 2 * exp 3

theorem multiplier_pos : 0 < multiplier := by unfold multiplier; positivity

def degree (n u v l a : ℕ) (r : ℝ) :=
  r^(u+v+l) * ((((n:ℝ)+u+v)^u / u.factorial) * (((a:ℝ)+u+v)^v / v.factorial))

private theorem cost_factor (m : ℕ) : multiplier^m*(1/2:ℝ)^m = exp (3*m) := by
  rw [← mul_pow,multiplier,show 2 * exp 3 * (1/2) = exp 3 by ring,Real.exp_mul_natCast]

theorem degree_bound {n u v l a : ℕ} {r : ℝ}
    (ha : a ≤ v+l) (hr : 0 ≤ r) (hs : multiplier*r ≤ 1) :
    degree n u v l a r ≤
      (1/2:ℝ)^(u+v+l) * exp (multiplier*r*n) * (multiplier*r)^a := by
  let x := multiplier*r
  let d : ℝ := n+(u:ℝ)+v
  let e : ℝ := a+(u:ℝ)+v
  have hm := multiplier_pos
  have hx : 0 ≤ x := mul_nonneg hm.le hr
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have ht : x*d + e ≤ 3*((u+v+l:ℕ):ℝ) + x*n := by
    have hy : (a:ℝ) ≤ (v:ℝ)+l := by exact_mod_cast ha
    have hz : x*((u:ℝ)+v) ≤ (u:ℝ)+v := mul_le_of_le_one_left (by positivity) hs
    unfold d e
    push_cast
    linarith only [hz,hy,Nat.cast_nonneg (α := ℝ) u,Nat.cast_nonneg (α := ℝ) l]
  apply le_of_mul_le_mul_left _ (pow_pos hm (u+v+l))
  rw [← mul_assoc,← mul_assoc,cost_factor,← Real.exp_add]
  calc
    _ = (((x*d)^u / u.factorial) * (e^v / v.factorial)) * x^(v+l) := by
      rw [degree,← mul_assoc,← mul_pow,mul_pow x d]
      change x^(u+v+l) * (d^u / u.factorial * (e^v / v.factorial)) = _
      rw [add_assoc u,pow_add]
      ring
    _ ≤ (exp (x*d) * exp e) * x^a :=
      mul_le_mul (mul_le_mul (Real.pow_div_factorial_le_exp _ (by positivity) u)
        (Real.pow_div_factorial_le_exp _ he v) (by positivity) (Real.exp_pos _).le)
        (pow_le_pow_of_le_one hx hs ha) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
