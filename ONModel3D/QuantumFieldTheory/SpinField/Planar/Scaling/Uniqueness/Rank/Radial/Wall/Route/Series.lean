module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Definition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Two elementary facts about a nonnegative power series. Its derivative
at zero is controlled by its value at one. A fixed increase from a positive
argument costs an arbitrarily small loss in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

def PositiveSeries (F : ℝ → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ ∀ t : ℝ, 0 ≤ t → HasSum (fun n => a n * t^n) (F t)

variable {F : ℝ → ℝ} {d β t H δ : ℝ}

theorem PositiveSeries.derivative (h : PositiveSeries F) (hd : HasDerivAt F d 0) : d ≤ F 1 := by
  obtain ⟨a,ha,hs⟩ := h
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with x hx hx'
  have hp : 0 < x := hx
  rw [zero_add,smul_eq_mul,inv_mul_le_iff₀ hp,sub_le_iff_le_add']
  refine hasSum_le (fun n => ?_) (hs x hp.le) ((hs 0 le_rfl).add ((hs 1 zero_le_one).mul_left x))
  cases n with
  | zero => simpa only [pow_zero,mul_one] using le_add_of_nonneg_right (mul_nonneg hp.le (ha 0))
  | succ n =>
    rw [zero_pow (Nat.succ_ne_zero _),mul_zero,zero_add,one_pow,mul_one,mul_comm x,pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left hp.le (pow_le_one₀ hp.le hx'.le)) (ha _)

theorem large (hβ : 0 < β) (hd : 0 < δ) :
    ∃ H : ℝ, β ≤ H ∧ 2*(β+1) ≤ β^(1-δ) * H^δ := by
  have h := (tendsto_rpow_atTop hd).const_mul_atTop (Real.rpow_pos_of_pos hβ (1-δ))
  exact ((eventually_ge_atTop β).and (h.eventually_ge_atTop (2*(β+1)))).exists

private theorem interpolate {x : ℝ} (n : ℕ) (hx : 0 ≤ x) (hβ : 0 < β) (ht : 0 ≤ t)
    (hH : 0 < H) (hb : 2*t ≤ β^(1-δ) * H^δ) :
    x*t^n ≤ (1/2:ℝ)^n * ((x*β^n)^(1-δ) * (x*H^n)^δ) := by
  have he (u s : ℝ) (hu : 0 < u) : (u^n)^s = (u^s)^n := by
    rw [← Real.rpow_natCast_mul hu.le, mul_comm (n:ℝ),Real.rpow_mul_natCast hu.le s n]
  have ha : x^(1-δ) * x^δ = x := by
    rw [← Real.rpow_add' hx (by linarith : 1 - δ + δ ≠ 0),
      sub_add_cancel,Real.rpow_one]
  rw [Real.mul_rpow hx (pow_nonneg hβ.le _),Real.mul_rpow hx (pow_nonneg hH.le _),
    he _ _ hβ,he _ _ hH]
  calc x*t^n ≤ x*((1/2:ℝ)*(β^(1-δ)*H^δ))^n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (by linarith only [hb]) _) hx
    _ = _ := by
      rw [mul_pow,mul_pow]
      conv_lhs => lhs; rw [← ha]
      ring

theorem PositiveSeries.bound (h : PositiveSeries F) (hβ : 0 < β) (ht : 0 ≤ t)
    (hH : 0 < H) (hd : 0 < δ) (hd' : δ < 1) (hb : 2*t ≤ β^(1-δ) * H^δ) :
    F t ≤ 2 * ((F β)^(1-δ) * (F H)^δ) := by
  obtain ⟨a,ha,hs⟩ := h
  refine hasSum_le (fun n => ?_) (hs t ht) (hasSum_geometric_two.mul_right _)
  have he (s : ℝ) (hp : 0 < s) : a n * s^n ≤ F s :=
    le_hasSum (hs s hp.le) n (fun j _ => mul_nonneg (ha j) (pow_nonneg hp.le _))
  refine (interpolate n (ha n) hβ ht hH hb).trans ?_
  have hp := Real.rpow_le_rpow (mul_nonneg (ha n) (pow_nonneg hβ.le _))
    (he _ hβ) (sub_nonneg.mpr hd'.le)
  have hq := Real.rpow_le_rpow (mul_nonneg (ha n) (pow_nonneg hH.le _)) (he _ hH) hd.le
  have hn : 0 ≤ F β := (mul_nonneg (ha n) (pow_nonneg hβ.le _)).trans (he _ hβ)
  have hn' := ha n
  exact mul_le_mul_of_nonneg_left (mul_le_mul hp hq (by positivity) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
