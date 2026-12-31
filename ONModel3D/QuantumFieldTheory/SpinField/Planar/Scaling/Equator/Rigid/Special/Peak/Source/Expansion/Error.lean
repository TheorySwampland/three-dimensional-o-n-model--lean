module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare two corrected covariances while varying the
positive external source. One small factor remains after
paying for both marks and both partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Insertion (cov)
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def Schedule.error (S : Schedule ν B) := (S.N*S.fee*S.full + S.N*(S.fee+S.full)*S.fee)*S.M^2

theorem error_price (S : Schedule ν B) {b r κ : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) b) (hk : κ ≤ S.σ/2) :
    let E := S.fee * b^(-(5:ℝ)) * r^(S.σ/2)
    let J := S.full * b^(-(4:ℝ))
    (S.N*E*J + S.N*(E+J)*E)*S.M^2 ≤ S.error*b^(-(10:ℝ))*r^κ := by
  intro E J
  have hN := S.separate
  have he := S.fee_nonneg
  have hj := S.full_nonneg
  have hp := hr.1
  have ht := hb.1
  have h₁ : J ≤ S.full*b^(-(5:ℝ)) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge ht hb.2 (by norm_num)) hj
  have h₂ : E ≤ S.fee*b^(-(5:ℝ)) := mul_le_of_le_one_right (by positivity)
    (rpow_le_one hp.le (hr.2.trans hb.2) (half_pos S.exponent.1).le)
  have h₃ : E ≤ S.fee*b^(-(5:ℝ))*r^κ :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hp (hr.2.trans hb.2) hk) (by positivity)
  have h₄ : 0 ≤ E := by unfold E; positivity
  have h₅ : 0 ≤ J := by unfold J; positivity
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hN) h₁ h₅ (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) hN) h₃ h₄ (by positivity)))
    (sq_nonneg S.M)).trans_eq ?_
  rw [Schedule.error,show b^(-(10:ℝ)) = (b^(-(5:ℝ)))^2 by
    rw [← rpow_mul_natCast ht.le]; norm_num]
  ring

variable {F : Frame} {S : Schedule F.ν B} {a l q x b u v t r κ : ℝ}
    {z : Site} {f g ω : Point 2 → ℝ}

def response (F : Frame) (a u v : ℝ) (z : Site) (f g ω : Point 2 → ℝ) (t : ℝ) :=
  F.pair u v z (affine f g (t/2)) ω / a^2

def weighted (F : Frame) (a u v : ℝ) (z : Site) (f g ω : Point 2 → ℝ) (V t : ℝ) :=
  (response F a u v z f g ω t - V) * (F.mass (affine f g (t/2)))^2

def adjusted (F : Frame) (a u v : ℝ) (z : Site) (f g ω : Point 2 → ℝ) (V r t : ℝ) :=
  measured F (affine f g (t/2)) (corrected F a (max u r) r 0 ω)
    (corrected F a (max v r) r z ω) - V * (F.mass (affine f g (t/2)))^2

theorem half_mem (ht : |t| ≤ 1/2) : |t/2| ≤ 1 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [ht]

theorem Line.error (h : Line F S a l q x b u v z f g ω)
    (hr : r ∈ Icc l b) (ht : |t| ≤ 1/2) (hk : κ ≤ S.σ/2) (V : ℝ) :
    |adjusted F a u v z f g ω V r t - weighted F a u v z f g ω V t| ≤
      S.error * b^(-(10:ℝ)) * r^κ := by
  have hh := half_mem ht
  have hf := h.segment.positive _ hh
  have hu := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ hh 0 (by simp)) (h.unit 0 (by simp)) h.left
  have hv := comparison h.slice h.ready rfl h.small S.exponent h.slow S.edge S.pos hf
    S.holder (h.regular _ hh z (by simp)) (h.unit z (by simp)) h.right
  have he := Cloud.cov_error (h.pairing _ hh) hu.1 hv.1 (hu.2 r hr) (hv.2 r hr)
  have hm := h.segment.mass _ hh
  have hp := zero_le_one.trans (Frame.mass_one h.segment.free h.segment.smooth
    hf.toCompactSource hf.nonneg)
  rw [adjusted,weighted,sub_mul,sub_sub_sub_cancel_right,measured,← sub_mul,abs_mul,
    abs_of_nonneg (sq_nonneg (F.mass (affine f g (t/2)))),response,Cloud.pair_leg,abs_sub_comm]
  rw [Real.dist_eq] at he
  exact (mul_le_mul he (pow_le_pow_left₀ hp hm 2) (sq_nonneg _)
    ((abs_nonneg _).trans he)).trans
      (error_price S h.range.1 ⟨h.ready.positive.trans_le hr.1,hr.2⟩ hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
