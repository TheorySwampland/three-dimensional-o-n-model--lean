module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Annulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the screening order to pay for the two errors in replacing
the moment by the response with a short cutoff. -/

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

def error (s ℓ J Y a : ℝ) (m : ℕ) := J*a^2*Profile.span s^Y/ℓ^m

def main (ℓ K Z a : ℝ) := K*a^2*ℓ^Z

theorem error_nonneg (hs : 0 < s) (hl : 0 < ℓ) (hj : 1 ≤ J) (Y a : ℝ) (m : ℕ) :
    0 ≤ error s ℓ J Y a m := by
  have := one_pos.trans_le (Profile.span_one hs)
  have := one_pos.trans_le hj
  unfold error
  positivity

theorem main_nonneg (hl : 0 < ℓ) (hk : 1 ≤ K) (Z a : ℝ) :
    0 ≤ main ℓ K Z a := by
  have := one_pos.trans_le hk
  unfold main
  positivity

namespace Index

variable (h : Index s ℓ k)
include h

theorem error_le (hl : s/2 ≤ τ) (hu : τ ≤ s) (hy : 1 ≤ Y) (hj : 1 ≤ J)
    (hm : (k+1)*Y+k ≤ (m:ℝ)) (a : ℝ) :
    error τ ℓ J Y a m ≤ J*a^2*s := by
  have hp := one_pos.trans_le hj
  have ht := (half_pos h.curve).trans_le hl
  have hv := rpow_le_rpow (zero_le_one.trans (Profile.span_one ht)) (h.length hl hu).2
    (zero_le_one.trans hy)
  rw [error,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hv (pow_nonneg h.positive.le _)).trans
      (h.payment hm)) (by positivity)

theorem error_price (hl : s/2 ≤ τ) (hu : τ ≤ s) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hj : 1 ≤ J) (hk : 1 ≤ K) (hm : (k+1)*Y+k ≤ (m:ℝ)) (a R : ℝ) :
    let M := (3*J+2*K)*a^2*ℓ^Z
    price s R ℓ (error s ℓ J Y a m) (error τ ℓ J Y a m) (main ℓ K Z a) ≤
      if 10^6*s ≤ R then M * boost s ℓ else M := by
  intro M
  have hp := one_pos.trans_le hj
  have hq := one_pos.trans_le hk
  have ht := h.positive
  have hs := h.curve
  have hz' := one_le_rpow h.one (zero_le_one.trans hz)
  have hh := h.error_le (half_le_self hs.le) le_rfl hy hj hm a
  have hi := h.error_le hl hu hy hj hm a
  have he := mul_le_mul_of_nonneg_left (h.upper.trans hz')
    (by positivity : 0 ≤ J*a^2)
  have h₁ := hh.trans he
  have h₂ := hi.trans he
  unfold price M
  split
  · have hg : s ≤ boost s ℓ :=
      (self_le_rpow_of_le_one hs.le h.upper (by norm_num : (7/8:ℝ) ≤ 1)).trans
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h.one))
    have hv := mul_le_mul_of_nonneg_left (hg.trans
      (le_mul_of_one_le_left (hs.le.trans hg) hz')) (by positivity : 0 ≤ J*a^2)
    unfold costDiff main
    linarith only [hh,hi,hv,mul_le_mul_of_nonneg_right h₂ (hs.le.trans hg),
      mul_nonneg (by positivity : 0 ≤ K*a^2*ℓ^Z) (hs.le.trans hg)]
  unfold main
  linarith only [h₁,h₂,show 0 ≤ J*a^2*ℓ^Z by positivity]

theorem spend (hl : s/2 ≤ τ) (hu : τ ≤ s) (hy : 1 ≤ Y) (hz : 1 ≤ Z)
    (hj : 1 ≤ J) (hk : 1 ≤ K) (hm : (k+1)*Y+k ≤ (m:ℝ)) (ho : 16*(Z+16) ≤ k)
    (hr : 0 < R) (he : R ≤ ℓ) (a : ℝ) :
    ℓ^4*R^(7/8:ℝ)*price s R ℓ (error s ℓ J Y a m) (error τ ℓ J Y a m)
      (main ℓ K Z a) ≤ (3*J+2*K)*10^6*a^2*s^(3/4:ℝ)*tail R := by
  have := one_pos.trans_le hj
  have := one_pos.trans_le hk
  have hv : 0 ≤ (3*J+2*K)*a^2 := by positivity
  refine (mul_le_mul_of_nonneg_left (h.error_price hl hu hy hz hj hk hm a R)
    (by positivity : 0 ≤ ℓ^4*R^(7/8:ℝ))).trans ?_
  split
  · have hb := (h.radial_power ho hr he).trans
      (le_mul_of_one_le_left (mul_nonneg (rpow_nonneg h.curve.le _) (tail_pos hr).le)
        (by norm_num : (1:ℝ) ≤ 10^6))
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hb hv).trans_eq ?_) <;> ring
  rename_i hh
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
    (h.small_power ho hr (le_of_not_ge hh)) hv).trans_eq ?_) <;> ring

end Index
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
