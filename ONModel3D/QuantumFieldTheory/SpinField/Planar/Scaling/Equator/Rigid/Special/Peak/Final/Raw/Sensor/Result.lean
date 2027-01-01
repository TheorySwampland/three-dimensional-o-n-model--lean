module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Sensor.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use a common transverse test for two neighboring curvatures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

namespace Raw.Tile

variable {P T : Tile} {B L R a C D₀ H : ℝ} {q z p x : Point 2}

theorem curvature_sensor (L : ℝ) (_hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ P T : Tile, ∀ (B : ℝ) (q : Point 2) (R : ℝ), 1 ≤ R →
      P.s*R^4 ≤ 1/10000 → P.s/2 ≤ T.s → T.s ≤ P.s → P.t = T.t →
      P.t ∈ Icc (0:ℝ) 1 → P.u = T.u → P.h = T.h → P.h ≤ P.s^4 →
      P.side = T.side → P.side ≤ 1 → P.center = T.center → P.s ≤ P.side →
      ‖P.center‖ ≤ R → ‖P.center‖ ≤ R*P.side →
      P.Regular B L q → T.Regular B L q → Patch P B → Patch T B →
      ∀ z : Point 2, ‖z‖ ≤ 1 → Moment.Test B q (fun w =>
        (P.test z w/P.factor-T.test z w/T.factor) /
          (C*R^10*P.s^(7/8:ℝ)*(1+B/P.side)^(1/8:ℝ)/P.side^3)) := by
  obtain ⟨A,hA,ha⟩ := compare_average L
  obtain ⟨H,hH,hf⟩ := test_bound L
  let C := A+1152*H
  have hc : 1 ≤ C := by unfold C; linarith only [hA,hH]
  refine ⟨2*C,by linarith only [hc],?_⟩
  intro P T B q R hR hk hs hs' ht ht' _ hh hh' hv _ hx hd hy hy' f g u v z hz
  have e : Paired P T B P.s R :=
    ⟨⟨u,half_le_self u.curve.le,le_rfl,hR,hk,hh',ht',hd,hy,hy'⟩,
      ⟨v,hs,hs',hR,hk,hh ▸ hh',ht ▸ ht',hv ▸ hd,hx ▸ hy,by rw [← hx,← hv]; exact hy'⟩,ht,hv,hx⟩
  have h₁ : 2*H ≤ C*R^10 := (show 2*H ≤ C by unfold C; linarith only [hA,hH]).trans
    (le_mul_of_one_le_right (zero_le_one.trans hc) (one_le_pow₀ hR))
  have h₂ : 0 < C*R^10 := (show 0 < 2*H by linarith only [hH]).trans_le h₁
  have hn := u.positive
  have he (w : Point 2) :
      (P.test z w/P.factor-T.test z w/T.factor) /
        (2*C*R^10*P.s^(7/8:ℝ)*(1+B/P.side)^(1/8:ℝ)/P.side^3) =
      (P.reduced z w-T.reduced z w) /
        (2*(C*R^10)*P.s^(7/8:ℝ)*(1+B/P.side)^(1/8:ℝ)) := by
    rw [factor,factor,← hv,mul_pow,mul_pow,mul_comm (P.side^3) (P.speed^3),
      mul_comm (P.side^3) (T.speed^3),← div_div _ (P.speed^3),← div_div _ (T.speed^3)]
    rw [← sub_div,div_div_eq_mul_div,div_mul_cancel₀ _ (pow_ne_zero 3 hn.ne'),mul_assoc 2 C]
    rfl
  simp only [he]
  refine holder (f := fun w => P.reduced z w-T.reduced z w) u.curve u.unit h₂ hn ?_ ?_ ?_ ?_
  · intro w hw
    by_contra h
    have h₃ := Function.notMem_support.mp (mt (fun hw => f.test_localized z hw) h)
    have h₄ := Function.notMem_support.mp (mt (fun hw => g.test_localized z hw) h)
    exact hw (by simp [reduced,h₃,h₄])
  · intro w
    refine (e.reduced_diff f g hf ha hz w).trans ?_
    rw [mul_comm P.s,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR (by decide : 3 ≤ 10)) (zero_le_one.trans hc)) u.curve.le
  · intro w
    have hm := abs_sub_le (P.reduced z w) 0 (T.reduced z w)
    rw [sub_zero,zero_sub,abs_neg] at hm
    refine hm.trans (le_trans ?_ (le_mul_of_one_le_right h₂.le
      (le_add_of_nonneg_right (div_nonneg u.unit.le hn.le))))
    linarith only [e.left.reduced_bound f hf hz w,e.right.reduced_bound g hf hz w,h₁]
  intro w y
  rw [sub_sub_sub_comm]
  have hm := abs_sub_le (P.reduced z w-P.reduced z y) 0 (T.reduced z w-T.reduced z y)
  rw [sub_zero,zero_sub,abs_neg] at hm
  have h₃ := e.left.reduced_distance f (zero_le_one.trans hH) hf hz w y
  have h₄ := e.right.reduced_distance g (zero_le_one.trans hH) hf hz w y
  rw [← hv] at h₄
  exact hm.trans ((add_le_add h₃ h₄).trans (by
    rw [← two_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [h₁,hH] : H ≤ C*R^10)
        (by norm_num)) (inv_pos.mpr hn).le) (norm_nonneg _)))

end Raw.Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
