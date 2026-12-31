module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Shape
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! The two opposite profiles differ from one at first order.
Their sum has a second order remainder with the same support. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim

open Real Set

variable {d w c z s : ℝ}

def slope (d : ℝ) := d * (1/2:ℝ)^(-(d+1))

def curve (d : ℝ) := d * slope (d+1)

theorem slope_pos (hd : 0 < d) : 0 < slope d := by unfold slope; positivity

theorem curve_pos (hd : 0 < d) : 0 < curve d :=
  mul_pos hd (slope_pos (by positivity))

theorem middle (d : ℝ) (hw : |w| ≤ 1/2) :
    ∃ u : ℝ, |u| ≤ |w| ∧ (1+w)^(-d)-1 = -d * (1+u)^(-(d+1)) * w := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*w| ≤ |w| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have hf (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => (1+t*w)^(-d)) (-d * (1+t*w)^(-(d+1))*w) t := by
    have ht' : 0 < 1+t*w := by linarith only [(abs_le.mp ((hh t ht).trans hw)).1]
    have h := (((hasDerivAt_id' t).mul_const w).const_add 1).rpow_const (p := -d) (Or.inl ht'.ne')
    refine h.congr_deriv ?_
    rw [show -d-1 = -(d+1) by ring]
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => (1+t*w)^(-d))
    (fun t => -d * (1+t*w)^(-(d+1))*w) zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  refine ⟨t*w,hh _ (Ioo_subset_Icc_self ht),?_⟩
  simpa only [one_mul,zero_mul,add_zero,one_rpow,sub_zero,div_one] using he.symm

theorem linear (hd : 0 < d) (hw : |w| ≤ 1/2) :
    |(1+w)^(-d)-1| ≤ slope d * |w| := by
  obtain ⟨u,hu,he⟩ := middle d hw
  have hu' : (1:ℝ)/2 ≤ 1+u := by linarith only [(abs_le.mp (hu.trans hw)).1]
  have h₀ : 0 ≤ 1+u := (by norm_num : (0:ℝ) ≤ 1/2).trans hu'
  rw [he,abs_mul,abs_mul,abs_neg,abs_of_pos hd,abs_of_nonneg (rpow_nonneg h₀ _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by norm_num) hu' (by linarith only [hd])) hd.le) (abs_nonneg _)

theorem quadratic (hd : 0 < d) (hw : |w| ≤ 1/2) :
    |(1+w)^(-d)-1 + d*w| ≤ curve d * w^2 := by
  obtain ⟨u,hu,he⟩ := middle d hw
  have hd' := add_pos hd one_pos
  have hh := (linear hd' (hu.trans hw)).trans
    (mul_le_mul_of_nonneg_left hu (slope_pos hd').le)
  rw [he,show -d * (1+u)^(-(d+1))*w + d*w = -d * ((1+u)^(-(d+1))-1)*w by ring,
    abs_mul,abs_mul,abs_neg,abs_of_pos hd]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hd.le) (abs_nonneg w)).trans_eq ?_
  rw [curve,← sq_abs w]
  ring

theorem both (hd : 0 < d) (hc : |c| ≤ 1) (hs : s ≤ 1/4) (hz : |z| ≤ 2*s) :
    |cap d c z - 1| ≤ 2*slope d*s ∧
    |cap d c z + cap d (-c) z - 2| ≤ 8*curve d*s^2 := by
  have hw : |c*z| ≤ 2*s := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hz
  have hw' : |c*z| ≤ 1/2 := by linarith only [hw,hs]
  refine ⟨(linear hd hw').trans ((mul_le_mul_of_nonneg_left hw (slope_pos hd).le).trans_eq
    (by ring)),?_⟩
  have ha := quadratic hd hw'
  have hb := quadratic hd (show |-(c*z)| ≤ 1/2 by rwa [abs_neg])
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 2) (curve_pos hd).le
  rw [sq_abs] at hv
  rw [neg_sq] at hb
  rw [cap,cap,neg_mul]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Rim
end
