module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Separate the far tail from the screened range after fixing
all polynomial losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}

def priority (C : ℝ) := 16*(C+16)

def order (C : ℝ) := C + priority C*(5+2*C+1/16)+1

namespace Index

variable (h : Index s ℓ k)
include h

theorem screened (hl : s/2 ≤ τ) (hu : τ ≤ s) (hc : 1 ≤ C)
    (hr : 1 ≤ R) (he : R ≤ ceiling ℓ k ^ priority C)
    (hm : (k+1)*Low.order C+k ≤ (m:ℝ)) :
    Profile.span τ^C*R^(5+2*C)/ℓ^m/τ ≤ s^(3/4:ℝ)*tail R := by
  have hp := h.positive
  have ht := (half_pos h.curve).trans_le hl
  have hv := zero_lt_one.trans_le hr
  have hi := zero_lt_one.trans_le h.major
  have ha := rpow_le_rpow (zero_le_one.trans (Profile.span_one ht))
    (h.length hl hu).2 (zero_le_one.trans hc)
  have hb := rpow_le_rpow hv.le he (by linarith only [hc] : (0:ℝ) ≤ 5+2*C+1/16)
  have hd := mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
    (h.above hl) (by positivity) (by positivity)
  rw [tail_large hr,rpow_neg hv.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh := (h.payment hm).trans (self_le_rpow_of_le_one h.curve.le h.upper
    (by norm_num : (3/4:ℝ) ≤ 1))
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right hd (pow_pos hp m).le).trans ?_)
  · rw [rpow_add hv (5+2*C) (1/16)]
    ring
  rw [Low.order,rpow_add hi _ 1,rpow_one,rpow_add hi C,rpow_mul hi.le] at hh
  exact hh

theorem distant (hl : s/2 ≤ τ) (hu : τ ≤ s) (hc : 1 ≤ C)
    (hr : 1 ≤ R) (he : ceiling ℓ k ^ priority C ≤ R) :
    Profile.span τ^(C+14)*R^(-(1/4:ℝ))/τ ≤ s^(3/4:ℝ)*tail R := by
  have ht := (half_pos h.curve).trans_le hl
  have hv := zero_lt_one.trans_le hr
  have hi := zero_lt_one.trans_le h.major
  have ha := rpow_le_rpow (zero_le_one.trans (Profile.span_one ht))
    (h.length hl hu).2 (by linarith only [hc] : (0:ℝ) ≤ C+14)
  have hd := mul_le_mul (mul_le_mul ha (h.above hl) (by positivity) (by positivity))
    (h.above (half_le_self h.curve.le)) (by have := h.curve; positivity) (by positivity)
  have hc' : ceiling ℓ k ^ (C+14)*ceiling ℓ k*ceiling ℓ k ≤ R^(3/16:ℝ) := by
    have hh := rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 3/16)
    rw [← rpow_mul hi.le] at hh
    refine le_trans (le_of_eq ?_) ((rpow_le_rpow_of_exponent_le h.major
      (show C+14+1+1 ≤ priority C*(3/16) by unfold priority; linarith only [hc])).trans hh)
    rw [rpow_add hi (C+14+1) 1,rpow_add hi (C+14) 1,rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (self_le_rpow_of_le_one h.curve.le h.upper (by norm_num : (3/4:ℝ) ≤ 1)) (tail_pos hv).le)
  rw [tail_large hr,show -(1/4:ℝ) = -(3/16)+ -(1/16) by norm_num,
    rpow_add hv,rpow_neg hv.le (3/16)]
  have hs := h.curve
  have hb : Profile.span τ^(C+14) / τ / s ≤ R^(3/16:ℝ) := by
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact hd.trans hc'
  have hf := mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ R^(-(1/16:ℝ)))
  have hz := rpow_pos_of_pos hv (3/16)
  field_simp at hf ⊢
  exact hf

end Index
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
