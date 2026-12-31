module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Expansion
import Mathlib.Tactic.Positivity

/-! Multiply each nonempty initial term by the same fugacity used
for later layers. The empty term continues as an ordinary stopped
history. This isolates its combined contribution at every height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)
open Precision (Stopped)

namespace Initial

variable {I : Type} {S R : Finset I} {E : I → Finset I} {n D : ℕ} {r t B y : ℝ}

theorem degree_scale (hy : 1 ≤ y) (hr : 0 ≤ r) {u v l a : ℕ}
    (h : 1 ≤ u+v+l) : y * degree n u v l a r ≤ degree n u v l a (y*r) := by
  rw [degree,degree,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right ((pow_one y).symm.trans_le (pow_le_pow_right₀ hy h))
    (by positivity)

private theorem signed_bound (E : I → Finset I) (R S : Finset I) (N : ℕ)
    (f g : ℕ → ℕ → ℕ → Finset I → ℝ) (y : ℝ) :
    |y * total E R S N (fun u v l V => f u v l V * g u v l V)| ≤
      total E R S N (fun u v l V => |y * f u v l V| * |g u v l V|) := by
  unfold total
  simp only [mul_sum,← mul_assoc]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => ?_)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => ?_)
  exact (abs_mul ..).le

theorem amplify (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : multiplier*(y*r) ≤ 1)
    (hl : exp (2*(multiplier*(y*r))*D) ≤ 2) (he : ∀ i ∈ S, (E i).card ≤ D)
    (hn : R.card ≤ D*n) (hB : 0 ≤ B) (ht : t ≤ 1)
    (N : ℕ) (f g : ℕ → ℕ → ℕ → Finset I → ℝ)
    (hf : ∀ u v l, ∀ V ∈ S.powerset, Attached E R V →
      f u v l V = 0 ∨ (1 ≤ u+v+l ∧ V.card ≤ v+l ∧
        |f u v l V| * exp V.card ≤ degree n u v l V.card r ∧
        ∃ z, Stopped B y (n+V.card) t (g u v l V) z))
    {x x₀ z : ℝ} (hx : x = x₀ + total E R S N (fun u v l V => f u v l V * g u v l V))
    (hx₀ : Stopped B y n t x₀ z) :
    y * |x-z| ≤ 9 * B * exp ((initialRate (y*r) D + t)*n) := by
  have hy' := zero_le_one.trans hy
  have hm := multiplier_pos
  have hu : 0 ≤ initialRate (y*r) D := by unfold initialRate; positivity
  have hb := (hx₀.error hy hB).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hu) (Nat.cast_nonneg n))) hB)
  have hyz (q : ℝ) : y*|q| = |y*q| := by rw [abs_mul,abs_of_nonneg hy']
  rw [hx,add_sub_right_comm,hyz,mul_add]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg hy']
  rw [show (9:ℝ) = 1+8 by norm_num,add_mul,one_mul,add_mul]
  refine add_le_add hb ((signed_bound _ _ _ _ _ _ _).trans ?_)
  refine charge (mul_nonneg hy' hr) hs hl he hn hB ht N
    (fun u v l V => y * f u v l V) g ?_
  intro u v l V hV ha
  rcases hf u v l V hV ha with h|⟨hk,hc,hf,z,hz⟩
  · exact Or.inl (by rw [h,mul_zero])
  refine Or.inr ⟨hc,?_,(hz.expansion hy).1⟩
  rw [abs_mul,abs_of_nonneg hy',mul_assoc]
  exact (mul_le_mul_of_nonneg_left hf hy').trans (degree_scale hy hr hk)

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
