module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical bounds for one member and for a difference in the
same pair of charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}

open scoped ContDiff
open Leibniz (Bounded)

variable {D A A' H τ L E C K G F : ℝ}

def costDiff (s ℓ A A' H : ℝ) := A + A' + boost s ℓ*(A'+H)

def constant (F G E K : ℝ) : ℝ :=
  10^10*((F+G)*E+F*K)

namespace Coeff

variable (h : Coeff F G L E K)
include h

theorem positive : 0 < constant F G E K := by
  have := h.first
  have := zero_lt_one.trans_le h.second
  have := zero_lt_one.trans_le h.third
  have := zero_lt_one.trans_le h.fourth
  unfold constant
  positivity

theorem first_bound (b : Box d u R ℓ x) (ha : 0 ≤ A) (hh : 0 ≤ H) :
    3*(8*(2^6*(F*R*(40*(A+H))))*(tile d u R x).toll (1/4) E/(tile d u R x).factor) ≤
      constant F G E K*R*(A+H)*cost R := by
  have hf := h.first
  have hg := zero_lt_one.trans_le h.second
  have he := zero_lt_one.trans_le h.third
  have hk := zero_lt_one.trans_le h.fourth
  have hr := b.positive
  have hc := cost_pos hr
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.toll h.third)
    (by positivity)) (by norm_num)).trans ?_
  suffices 3*8*2^6*F*40*(2*E) ≤ constant F G E K by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right this hr.le) (by positivity)) hc.le)
    exact le_of_eq (by ring)
  unfold constant
  linarith only [mul_pos hf he,mul_pos hg he,mul_pos hf hk]

theorem second_bound (b : Box d u R ℓ x)
    (ha : 0 ≤ A) (ha' : 0 ≤ A') (hh : 0 ≤ H) :
    3*(8*(2^6*(F*R*(40*(A+H*(10000*d.s*ℓ^2)+A'))+G*R*(d.s*ℓ^2)*(40*(A'+H))))*
        (tile d u R x).toll (1/4) E/(tile d u R x).factor +
      8*(2^6*(F*R*(40*(A'+H)))*(K*boost d.s ℓ*cost R))) ≤
      constant F G E K*R*costDiff d.s ℓ A A' H*cost R := by
  have hf := h.first
  have hg := zero_lt_one.trans_le h.second
  have he := zero_lt_one.trans_le h.third
  have hk := zero_lt_one.trans_le h.fourth
  have hr := b.positive
  have hc := cost_pos hr
  have hs := b.curvature_pos
  have hy := b.gain_pos
  let V := costDiff d.s ℓ A A' H
  have hv : 0 ≤ V := by unfold V costDiff; positivity
  have h₁ : A+H*(10000*d.s*ℓ^2)+A' ≤ 10000*V := by
    unfold V costDiff
    linarith only [ha,ha',mul_nonneg hy.le ha',mul_le_mul_of_nonneg_right b.gain_le hh]
  have h₂ : d.s*ℓ^2*(A'+H) ≤ V :=
    (mul_le_mul_of_nonneg_right b.gain_le (add_nonneg ha' hh)).trans
      (le_add_of_nonneg_left (add_nonneg ha ha'))
  have h₃ : boost d.s ℓ*(A'+H) ≤ V := le_add_of_nonneg_left (add_nonneg ha ha')
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (by positivity : 0 ≤ F*R)) (show G*R*(d.s*ℓ^2)*(40*(A'+H)) ≤ G*R*40*V from
          le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₂ (by positivity))))
      (by norm_num : (0:ℝ) ≤ 2^6)) (by norm_num : (0:ℝ) ≤ 8))
    (b.toll h.third) ?_ (by positivity)) (show
      8*(2^6*(F*R*(40*(A'+H)))*(K*boost d.s ℓ*cost R)) ≤ 8*2^6*F*R*40*K*cost R*V from
        le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₃ (by positivity))))
    (by norm_num : (0:ℝ) ≤ 3)).trans ?_
  · have hp := b.patch.positive
    have hq := one_pos.trans_le b.speed.1
    unfold Tile.toll Tile.factor
    positivity
  · suffices 3*8*2^6*((F*40*10000+G*40)*(2*E)+F*40*K) ≤ constant F G E K by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this hr.le) hv) hc.le)
      exact le_of_eq (by unfold V; ring)
    unfold constant
    linarith only [mul_pos hf he,mul_pos hg he,mul_pos hf hk]

end Coeff
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
