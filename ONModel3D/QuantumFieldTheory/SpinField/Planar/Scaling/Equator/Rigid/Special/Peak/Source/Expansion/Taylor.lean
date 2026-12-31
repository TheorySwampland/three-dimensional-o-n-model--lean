module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Remainder
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Control the Taylor remainder after normalization by a squared positive factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Real Filter
open scoped Topology

variable {K L t : ℝ} {f g : ℝ → ℝ}

def Taylor (K : ℝ) (f : ℝ → ℝ) : Prop :=
  DifferentiableAt ℝ f 0 ∧ |deriv f 0| ≤ K ∧
    ∀ t : ℝ, |t| ≤ 1/2 → |f t - f 0 - deriv f 0*t| ≤ K*t^2

theorem Series.taylor (h : Series K f) : Taylor (2*K) f := by
  have hK := h.nonneg
  obtain ⟨c,hc,hs⟩ := h
  have hd := derivative hK hc hs
  refine ⟨hd.differentiableAt,by rw [hd.deriv]; linarith only [hc 1,hK],?_⟩
  intro t ht
  have hx : ∀ i, |c i * (1:ℝ)^i| ≤ K := by simpa using hc
  have hr := remainder (f := f) one_pos hK hx (hs t (by linarith only [ht])) ht 2
  rw [Finset.sum_range_succ,Finset.sum_range_one,pow_zero,mul_one,pow_one,div_one,sq_abs] at hr
  rw [hd.deriv,at_zero hs,sub_sub]
  exact hr

theorem Taylor.nonneg (h : Taylor K f) : 0 ≤ K := (abs_nonneg _).trans h.2.1

theorem Taylor.change (h : Taylor K f) (ht : |t| ≤ 1/2) :
    |f t - f 0| ≤ 2*K*|t| := by
  have hw := mul_le_mul_of_nonneg_right h.2.1 (abs_nonneg t)
  have hv := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg t)
    (by linarith only [ht] : |t| ≤ 1)) h.nonneg
  rw [← sq,sq_abs] at hv
  have hc := abs_add_le (f t-f 0-deriv f 0*t) (deriv f 0*t)
  rw [sub_add_cancel,abs_mul] at hc
  linarith only [hc,hw,hv,h.2.2 t ht]

theorem Taylor.mul (h : Taylor K f) (k : Taylor L g) (hf : |f 0| ≤ K) (hg : |g 0| ≤ L) :
    Taylor (6*K*L) (f*g) := by
  have hK := h.nonneg
  have hL := k.nonneg
  refine ⟨h.1.mul k.1,?_,?_⟩
  · rw [deriv_mul h.1 k.1]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.2.1 hg (abs_nonneg _) hK,
      mul_le_mul hf k.2.1 (abs_nonneg _) hK,mul_nonneg hK hL]
  intro t ht
  rw [deriv_mul h.1 k.1,Pi.mul_apply,Pi.mul_apply,
    show f t*g t - f 0*g 0 - (deriv f 0*g 0 + f 0*deriv g 0)*t =
      (f t-f 0)*(g t-g 0) + ((f t-f 0-deriv f 0*t)*g 0 + f 0*(g t-g 0-deriv g 0*t))
      by ring]
  refine (abs_add_le ..).trans ((add_le_add le_rfl (abs_add_le ..)).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have he := mul_le_mul (h.change ht) (k.change ht) (abs_nonneg _) (by positivity)
  rw [show 2*K*|t| *(2*L*|t|) = 4*K*L*t^2 by
    rw [← sq_abs t];ring] at he
  linarith only [he,mul_le_mul (h.2.2 t ht) hg (abs_nonneg _) (by positivity),
    mul_le_mul hf (k.2.2 t ht) (abs_nonneg _) hK]

def reciprocal (L : ℝ) := 1+L+2*L^2
def price (K L : ℝ) := 6*(6*K*reciprocal L)*reciprocal L

theorem Taylor.recip (k : Taylor L g) (hg : ∀ t : ℝ, |t| ≤ 1/2 → 1 ≤ g t) :
    Taylor (reciprocal L) g⁻¹ := by
  have hL := k.nonneg
  have hz := hg 0 (by norm_num)
  have hp : 0 < g 0 := zero_lt_one.trans_le hz
  have hs : 1 ≤ g 0^2 := one_le_pow₀ hz
  refine ⟨(k.1.hasDerivAt.inv hp.ne').differentiableAt,?_,?_⟩
  · rw [deriv_inv'' k.1 hp.ne',abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hp)]
    unfold reciprocal
    exact (div_le_self (abs_nonneg _) hs).trans
      (k.2.1.trans (by linarith only [sq_nonneg L]))
  intro t ht
  have hr := hg t ht
  have hv := zero_lt_one.trans_le hr
  rw [deriv_inv'' k.1 hp.ne',Pi.inv_apply,Pi.inv_apply,
    show (g t)⁻¹-(g 0)⁻¹-(-deriv g 0/g 0^2)*t =
      -(g t-g 0-deriv g 0*t)/(g 0*g t)+
        (deriv g 0*t*(g t-g 0))/(g 0^2*g t) by field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_neg,abs_div,abs_of_pos (mul_pos hp hv),
    abs_of_pos (mul_pos (sq_pos_of_pos hp) hv)]
  refine (add_le_add (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hz hr))
    (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hs hr))).trans ?_
  rw [abs_mul,abs_mul]
  have he := mul_le_mul (mul_le_mul_of_nonneg_right k.2.1 (abs_nonneg t)) (k.change ht)
    (abs_nonneg _) (by positivity)
  rw [show L*|t| *(2*L*|t|) = 2*L^2*t^2 by rw [← sq_abs t];ring] at he
  unfold reciprocal
  linarith only [he,k.2.2 t ht,sq_nonneg t]

theorem Taylor.div (h : Taylor K f) (k : Taylor L g)
    (hg : ∀ t : ℝ, |t| ≤ 1/2 → 1 ≤ g t) (hf : |f 0| ≤ K) :
    Taylor (price K L) (fun t => f t / g t^2) := by
  have hi := k.recip hg
  have hr : |(g⁻¹) 0| ≤ reciprocal L := by
    have h₁ := hg 0 (by norm_num)
    rw [Pi.inv_apply,abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le h₁))]
    unfold reciprocal
    linarith only [inv_le_one_of_one_le₀ h₁,k.nonneg,sq_nonneg L]
  have he : |(f*g⁻¹) 0| ≤ 6*K*reciprocal L := by
    rw [Pi.mul_apply,abs_mul]
    linarith only [mul_le_mul hf hr (abs_nonneg _) h.nonneg,mul_nonneg h.nonneg hi.nonneg]
  have hv := (h.mul hi hf hr).mul hi he hr
  rw [show (fun t => f t / g t^2) = f*g⁻¹*g⁻¹ by
    funext t
    simp only [Pi.mul_apply,Pi.inv_apply,div_eq_mul_inv,sq,mul_inv_rev,mul_assoc]]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
