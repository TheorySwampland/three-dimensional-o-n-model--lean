module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Ring.Cover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrate the angular envelope. In the central regime the exact
primitive of the squared denominator pays two powers of the radius,
leaving a summable bound on both sides of unit scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width width_pos)
open scoped Topology

variable {t s u h R q a b r L : ℝ} {x : Point 2}

open Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_zero cut_smooth)
open Source.Lattice (Window probe active_gap)

namespace Data

variable {d : Data} {C K ε D : ℝ} {m : ℕ}

def decay (n : ℝ) := if n ≤ 1 then n^(1/4:ℝ) else n^(-(1/4:ℝ))

theorem decay_pos {n : ℝ} (hn : 0 < n) : 0 < decay n := by
  unfold decay
  split <;> positivity

theorem continuous_central (n : ℝ) :
    ContinuousOn (fun u : ℝ => n^(33/20:ℝ)/(1+u*n^2)^2) (Icc 0 1) :=
  continuousOn_const.div
    ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 2)
    fun u hu => by have := hu.1; positivity

theorem continuous_envelope (n : ℝ) :
    ContinuousOn (envelope n) (Icc 0 1) := by
  by_cases hn : n ≤ 1
  · simpa only [show envelope n = (fun _ => n^(7/8:ℝ)) from funext
      (fun _ => ite_eq_left hn)] using
      (continuousOn_const (s := Icc (0:ℝ) 1) (c := n^(7/8:ℝ)))
  simp only [show envelope n = (fun u => n^(-(19/20:ℝ)) + n^(33/20:ℝ)/(1+u*n^2)^2)
    from funext (fun _ => ite_eq_right hn)]
  exact continuousOn_const.add (continuous_central n)

theorem integral_central (n : ℝ) :
    (∫ u in (0:ℝ)..1, n^(33/20:ℝ)/(1+u*n^2)^2) = n^(33/20:ℝ)/(1+n^2) := by
  let f := fun u : ℝ => n^(33/20:ℝ) * (u / (1+u*n^2))
  have hd (u : ℝ) (hu : u ∈ uIcc (0:ℝ) 1) :
      HasDerivAt f (n^(33/20:ℝ)/(1+u*n^2)^2) u := by
    rw [uIcc_of_le zero_le_one] at hu
    have hp : 0 < 1+u*n^2 := by have := hu.1; positivity
    have ha := (hasDerivAt_id' u).div
      (((hasDerivAt_id' u).mul_const (n^2)).const_add 1) hp.ne'
    convert ha.const_mul (n^(33/20:ℝ)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_central n).intervalIntegrable_of_Icc zero_le_one)]
  simp [f,div_eq_mul_inv]

theorem integral_envelope {n : ℝ} (hn : 0 < n) :
    (∫ u in (0:ℝ)..1, envelope n u) ≤ 2*decay n := by
  by_cases h : n ≤ 1
  · simp only [envelope,h,ite_true,decay,intervalIntegral.integral_const,sub_zero,one_smul]
    linarith only [rpow_le_rpow_of_exponent_ge hn h (by norm_num : (1:ℝ)/4 ≤ 7/8),
      show 0 ≤ n^(1/4:ℝ) by positivity]
  simp only [envelope,ite_eq_right h,decay]
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((continuous_central n).intervalIntegrable_of_Icc zero_le_one),integral_central,
    intervalIntegral.integral_const,sub_zero,one_smul,two_mul]
  refine add_le_add (rpow_le_rpow_of_exponent_le (le_of_not_ge h)
    (by norm_num)) ?_
  refine (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hn)
    (le_add_of_nonneg_left zero_le_one)).trans ?_
  rw [← Real.rpow_two,← Real.rpow_sub hn]
  exact rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)

theorem estimate :
    ∃ D > (0:ℝ), ∀ {d : Data}, d.Valid →
      ∀ {C K ε a : ℝ} {m}, 1 ≤ C → 1 ≤ K → 0 < ε → d.ready C K ε a m →
      ∀ R > (0:ℝ), |d.band R| ≤ D*rate d.s C K a * decay (length d.s R) := by
  obtain ⟨H,hH,hh⟩ := shell_bound
  refine ⟨2*H,by positivity,?_⟩
  intro d e C K ε a m hc hk hε hd R hr
  have hp := rate_nonneg e.curve hc hk a
  have hn : 0 < length d.s R := div_pos hr (width_pos e.curve)
  by_cases hb : R ≤ 10*d.upper
  · have h₁ := ((continuous_spatial e hr).abs).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    have h₂ := ((continuousOn_const (c := H*rate d.s C K a)).mul (continuous_envelope (length d.s R))).intervalIntegrable_of_Icc
      (μ := volume) zero_le_one
    unfold band
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
      ((intervalIntegral.integral_mono_on zero_le_one h₁ h₂
        (fun _ hu => hh e hc hk hε hd hu hr hb)).trans ?_)
    simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (integral_envelope hn) (mul_nonneg hH.le hp)).trans_eq
      (by ring)
  rw [band_zero e hr (Or.inr (by linarith only [lt_of_not_ge hb])),abs_zero]
  exact mul_nonneg (mul_nonneg (mul_pos two_pos hH).le hp) (decay_pos hn).le

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Radial
end
