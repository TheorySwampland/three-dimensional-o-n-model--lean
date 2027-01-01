module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true magnetic ratio has a uniform tail in the moving chart.
Start the amplitude comparison at the same bounded shift for all
positions to include lengths less than one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

open NonGaussian Stress.Fixed
open Equator.Quiet.Profile (gain amp amp_pos amp_ratio gain_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {G : Frame} {B L : ℝ}

def scalePrice (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : ℝ) :=
  1 ≤ B ∧ ∀ t l : ℝ, 0 ≤ l →
    B⁻¹ ≤ amp ν t / amp ν (t+l) ∧ amp ν t / amp ν (t+l) ≤ B * exp (3/4*l)

theorem scale_price (hν : IsFreeBoundaryState betaChi ν) : ∃ B, scalePrice ν B :=
  amp_ratio hν

theorem scalePrice.amplitude (h : scalePrice ν B) (hC : 1 ≤ C)
    (hL : 0 ≤ log C + L) (T : ℝ) :
    amp ν T / amp ν (T+L) ≤ B^2 * exp (3/4*(log C+L)) := by
  have h₀ := (h.2 (T-log C) (log C) (log_nonneg hC)).1
  rw [sub_add_cancel] at h₀
  have h₁ := (h.2 (T-log C) (log C+L) hL).2
  rw [← add_assoc,sub_add_cancel] at h₁
  have hB := zero_lt_one.trans_le h.1
  have he := one_div_le_one_div_of_le (inv_pos.mpr hB) h₀
  rw [one_div,one_div,inv_div,inv_inv] at he
  have ha := amp_pos ν (T-log C)
  have hm := mul_le_mul he h₁ (div_pos ha (amp_pos ..)).le hB.le
  rw [div_mul_div_cancel₀ ha.ne',← mul_assoc,← sq] at hm
  exact hm

theorem scalePrice.gain_le (h : scalePrice ν B) (hC : 1 ≤ C)
    (hy : (1+‖y‖)^2 ≤ C*exp L) (T : ℝ) :
    gain ν T (exp L) ≤ B^2 * C^3 * (1+‖y‖)^(-(17/4:ℝ)) := by
  have hc := zero_lt_one.trans_le hC
  have he := Real.log_le_log (pow_pos (show 0 < 1+‖y‖ by positivity) 2) hy
  rw [log_pow,log_mul hc.ne' (exp_pos _).ne',log_exp] at he
  push_cast at he
  have hy' := log_nonneg (le_add_of_nonneg_right (norm_nonneg y))
  have hL : 0 ≤ log C + L := by linarith only [hy',he]
  rw [gain,log_exp]
  refine (mul_le_mul_of_nonneg_left (h.amplitude hC hL T) (by positivity :
    0 ≤ (exp L ^ 3)⁻¹)).trans ?_
  rw [mul_left_comm, mul_assoc (B^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [show C^3 = exp (3*log C) by rw [mul_comm,exp_mul,exp_log hc]; norm_cast,
    rpow_def_of_pos (by positivity),← exp_add,← exp_mul_natCast,← exp_neg,← exp_add,exp_le_exp]
  push_cast
  linarith only [he,hy']

def sourcePrice (B K : ℝ) := B^2 * (lengthCost K)^3

theorem Units.gain_price (h : Units t s x v K) (hb : scalePrice ν B) (T : ℝ) (y : Point 2) :
    gain ν T (exp (lengthLog t s x v y)) ≤
      sourcePrice B K * (1+‖y‖)^(-(17/4:ℝ)) :=
  hb.gain_le (lengthCost_one h.one) (h.length y).1 T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
