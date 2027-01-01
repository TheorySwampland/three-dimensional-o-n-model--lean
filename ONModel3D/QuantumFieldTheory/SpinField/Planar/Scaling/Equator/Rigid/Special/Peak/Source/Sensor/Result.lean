module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A comparison of two widths as a single physical test.
The power lost in the comparison is precisely the required
Hölder exponent of that test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile

open MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

theorem compare_sensor (L : ℝ) (_hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ B > (0:ℝ), ∀ q, ∀ P Q : Tile, P.Regular B L q → Q.Regular B L q →
      P.t = Q.t → P.s = Q.s → P.u = Q.u → P.center = Q.center →
      P.side = Q.side → P.speed = Q.speed →
      P.width = P.h*breadth P.t P.s P.center P.u →
      Q.width = Q.h*breadth Q.t Q.s Q.center Q.u → Q.width ≤ P.width →
      ∀ z : Point 2, ‖z‖ ≤ 1 → Moment.Test B q (fun w =>
        (P.test z w-Q.test z w) /
          (C*(max (P.width/(P.side*P.speed)) (max P.h Q.h))^(7/8:ℝ)*
            (1+B/(P.side*P.speed))^(1/8:ℝ))) := by
  obtain ⟨H,hH,h⟩ := joint L
  obtain ⟨D,hD,d⟩ := test_bound L
  let C := H+2*D
  have hc : 1 ≤ C := by unfold C; linarith only [hH,hD]
  refine ⟨2*C,by linarith only [hc],?_⟩
  intro B hB q P Q e f ht hs hu hx ha hv hP hQ hW z hz
  have he : Aligned P Q := ⟨ht,hs,hu,hx,ha,hv,hP,hQ,hW⟩
  have hk := mul_pos e.positive e.fast
  refine holder (f := fun w => P.test z w-Q.test z w) (size_pos e Q) hB
    (zero_lt_one.trans_le hc) hk ?_ ?_ ?_ ?_
  · intro w hw
    by_contra hn
    exact hw (sub_eq_zero.mpr ((Function.notMem_support.mp
      (mt (fun hw => e.test_localized z hw) hn)).trans (Function.notMem_support.mp
        (mt (fun hw => f.test_localized z hw) hn)).symm))
  · intro w
    exact (h he e f z hz w).trans (mul_le_mul_of_nonneg_right
      (show H ≤ C by unfold C; linarith only [hD]) (size_pos e Q).le)
  · intro w
    have hh := abs_sub_le (P.test z w) 0 (Q.test z w)
    rw [sub_zero,zero_sub,abs_neg] at hh
    refine hh.trans (le_trans ?_ (le_mul_of_one_le_right
      (zero_le_one.trans hc) (le_add_of_nonneg_right (div_nonneg hB.le hk.le))))
    unfold C
    linarith only [(d e z hz).1 w,(d f z hz).1 w,hH]
  intro w y
  have h₁ := (d e z hz).2 w y
  have h₂ := (d f z hz).2 w y
  rw [← ha,← hv] at h₂
  rw [sub_sub_sub_comm]
  have hh := abs_sub_le (P.test z w-P.test z y) 0 (Q.test z w-Q.test z y)
  rw [sub_zero,zero_sub,abs_neg] at hh
  exact hh.trans ((add_le_add h₁ h₂).trans (by
    rw [← two_mul,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show D ≤ C by unfold C; linarith only [hH,hD])
        (by norm_num)) (inv_pos.mpr hk).le) (norm_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile
end
