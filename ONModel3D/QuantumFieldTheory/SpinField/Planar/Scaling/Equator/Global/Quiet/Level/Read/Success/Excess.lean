module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stretched exponential moment pays for the excess above
a cubic threshold. Two such bounds suffice for the logarithm of a
positive half-shell product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open Finset MeasureTheory Real StatisticalMechanics
open Wall (meter meter_cube)
open Slit (Moment)
open Equator.Prior (Cut flat)
open Equator.Prior.Sheet (gain gain_info)
open Equator.Prior.Volume
open Equator.Plane (sample)
open UniqueCFT.Entropy

variable {A D L t V : ℝ}

private theorem cube_exp (ht : 1 ≤ t) {z : ℝ} (hz : 4*t ≤ z) : z^3 ≤ exp (-t^2) * exp (z^2) := by
  have h₀ : 0 ≤ z := by linarith
  have h₁ := pow_le_pow_left₀ h₀ (le_trans (le_add_of_nonneg_right one_pos.le) (add_one_le_exp z)) 3
  refine h₁.trans ?_
  rw [pow_succ,sq (exp z),← exp_add,← exp_add,← exp_add]
  refine exp_le_exp.mpr ?_
  have h₂ := mul_le_mul_of_nonneg_right ht h₀
  have h₃ := mul_le_mul_of_nonneg_right hz (zero_le_one.trans ht)
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hz h₀,sq_nonneg t]

private theorem meter_pay (ha : 0 < A) (ht : 1 ≤ t) (hV : A*(4*t)^3 ≤ V) (x : ℝ) :
    max 0 (x - V) ≤ A*exp (-t^2) * meter (x/A) := by
  have ht' := zero_lt_one.trans_le ht
  have hV' : 0 ≤ V := (show 0 ≤ A*(4*t)^3 by positivity).trans hV
  rcases le_or_gt x V with hx|hx
  · rw [max_eq_left (sub_nonpos.mpr hx)]
    exact mul_nonneg (by positivity) (Wall.meter_pos _).le
  let z := (x/A)^(1/3:ℝ)
  have h₀ := div_nonneg (hV'.trans hx.le) ha.le
  have he : z^3 = x/A := by
    unfold z
    rw [← Real.rpow_mul_natCast h₀]
    norm_num
  have h₁ : 0 ≤ z := Real.rpow_nonneg h₀ _
  have hz : 4*t ≤ z := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) h₁
    rw [he,le_div_iff₀ ha,mul_comm]
    exact hV.trans hx.le
  have h₂ : meter (x/A) = exp (z^2) := by rw [← he,meter_cube h₁]
  rw [max_eq_right (sub_nonneg.mpr hx.le),h₂,mul_assoc]
  refine (sub_le_self x hV').trans ?_
  rw [← div_le_iff₀' ha,← he]
  exact cube_exp ht hz

theorem excess_pay {μ : Measure Config} [IsProbabilityMeasure μ] {f : Config → ℝ}
    (h : Moment μ f A (exp D)) (ht : 1 ≤ t) (hL : D + L ≤ t^2) (hV : A*(4*t)^3 ≤ V) :
    (∫ σ, excess f V σ ∂μ) ≤ A * exp (-L) := by
  have hi := integrable (continuous_excess h.continuous V) μ
  refine (integral_mono hi (h.finite.const_mul (A*exp (-t^2)))
    fun σ => meter_pay h.pos ht hV (f σ)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.bound (mul_nonneg h.pos.le (exp_pos _).le)).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hL])) h.pos.le

variable {n : ℕ} {Z P R : Finset Sweep.Site} {T : Finset Site}

def PairCost (n : ℕ) (Z P R : Finset Sweep.Site) (T : Finset Site) (A D : ℝ) : Prop :=
  Moment (sample n).toMeasure (gain n (flat Z) (flat P) (flat R)) A (exp D) ∧
  Moment (sample n).toMeasure (gain n (flat Z) T (flat P ∪ flat R)) A (exp D)

theorem PairCost.pay (h : PairCost n Z P R T A D) (c : Cut n Z P R T)
    (ht : 1 ≤ t) (hL : D + L ≤ t^2) (hV : 2*(A*(4*t)^3) ≤ V) :
    (cube n).expect (above n Z P R T V) ≤ 2*(A * exp (-L)) := by
  let f := gain n (flat Z) (flat P) (flat R)
  let g := gain n (flat Z) T (flat P ∪ flat R)
  have h₀ := zero_le_one.trans ht
  have ha := h.1.pos
  have hv : A*(4*t)^3 ≤ V/2 := by linarith only [hV]
  have hv' : 0 ≤ V := (show 0 ≤ 2*(A*(4*t)^3) by positivity).trans hV
  have he : ∀ σ, above n Z P R T V σ ≤ excess f (V/2) σ + excess g (V/2) σ := by
    intro σ
    have hg : g σ = (cube n).info (flat Z ∪ (flat P ∪ flat R)) (flat Z ∪ T) σ := by
      rw [← gain_info (ends_record c),show g = gain n (flat Z) T (flat P ∪ flat R) from rfl,
        gain,gain,union_right_comm (flat Z) T (flat P ∪ flat R)]
      ring
    have hf : f σ = (cube n).info (flat Z ∪ flat P) (flat Z ∪ flat R) σ :=
      gain_info (ends_disjoint c) σ
    rw [above,log_kernel c,← hf,← hg,excess,excess]
    have h₁ := le_max_left 0 (f σ - V/2)
    have h₂ := le_max_left 0 (g σ - V/2)
    have h₃ := le_max_right 0 (f σ - V/2)
    have h₄ := le_max_right 0 (g σ - V/2)
    exact max_le (add_nonneg h₁ h₂) (by linarith only [h₁,h₂,h₃,h₄,hv'])
  rw [← cube_integral (Finset.Subset.refl _) (continuous_above V) (above_depends c V)]
  have hi := integrable (continuous_excess h.1.continuous (V/2)) (sample n).toMeasure
  have hj := integrable (continuous_excess h.2.continuous (V/2)) (sample n).toMeasure
  refine (integral_mono (integrable (continuous_above V) _) (hi.add hj) he).trans ?_
  simp only [Pi.add_apply,integral_add hi hj,two_mul]
  exact add_le_add (excess_pay h.1 ht hL hv) (excess_pay h.2 ht hL hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
