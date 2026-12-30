module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Clip
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A high moment allows a bounded replacement at the selected
precision. The same clipping map works on an exterior approximation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Taylor (logChange)
open scoped Classical

variable {P : Precision} {i j k n : ℕ} {X I J : Type} [Fintype X]
    {p q : Law X} {f g h : X → ℝ} {u : X → I} {M B : ℝ}

theorem Precision.trim_cost (P : Precision) (n : ℕ) :
    (P.H^n)^(P.reserve+1)/(P.H^(n+1))^P.reserve ≤ P.err n := by
  rw [div_le_iff₀ (_root_.pow_pos (P.pow_pos _) _),pow_succ',pow_succ P.H n,
    mul_pow,Precision.err]
  have h := mul_le_mul_of_nonneg_left P.tail
    (mul_nonneg (P.pow_pos n).le (_root_.pow_pos (P.pow_pos n) P.reserve).le)
  rw [mul_one] at h
  exact h.trans_eq (by ring)

theorem Moment.trim (hf : Moment p ((P.reserve+1)*k) (P.H^i) f) :
    Moment p k (P.err i) (fun x => f x - Spin.cut (P.H^(i+1)) (f x)) := by
  have h := P.pow_pos (i+1)
  refine ⟨P.err_nonneg _,le_trans ?_ (pow_le_pow_left₀ (by have := P.pos; positivity)
    (P.trim_cost i) k)⟩
  rw [div_pow,← pow_mul]
  refine le_trans ?_ (div_le_div_of_nonneg_right hf.bound (by positivity))
  have he := p.mean_mono fun x => pow_le_pow_left₀ (abs_nonneg _)
    (Spin.cut_error h (f x) P.reserve) k
  simpa only [div_pow,← pow_mul,Law.mean,← mul_div_assoc,← sum_div] using he

theorem cut_distance {T x y : ℝ} (hx : |x| ≤ T) : |x-Spin.cut T y| ≤ |x-y| := by
  have he : Spin.cut T x = x := by
    rw [Spin.cut,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]
  have ht : |Spin.cut T x - Spin.cut T y| ≤ |x-y| := by
    unfold Spin.cut
    rw [max_comm (-T),max_comm (-T)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))] using
      abs_min_sub_min_le_max T x T y
  rwa [he] at ht

theorem Moment.cap (hf : Moment p k M (fun x => f x - g x)) (hb : ∀ x, |f x| ≤ B) :
    Moment p k M (fun x => f x - Spin.cut B (g x)) :=
  hf.dom fun x => cut_distance (hb x)

theorem Precision.sum_bound (P : Precision) (s : Finset I) {f : I → ℝ}
    (hs : (s.card:ℝ) ≤ P.H) (h : ∀ i ∈ s, |f i| ≤ P.H^n) :
    |∑ i ∈ s, f i| ≤ P.H^(n+1) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,nsmul_eq_mul,pow_succ']
  exact mul_le_mul_of_nonneg_right hs (P.pow_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
