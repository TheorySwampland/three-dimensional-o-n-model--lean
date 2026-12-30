module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Apply
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Determine the formal power attached to a leg from the scalar
dilation at the fixed radix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power

open Filter MvPowerSeries
open scoped Topology

variable {σ : Type} (t : MvPowerSeries σ ℝ) (b : ℝ) {x y Δ : ℝ}

def degree (b u : ℝ) := -Real.log u / Real.log b

def character (x : ℝ) := lift t (fun u => x ^ degree b u)

def dimension := lift t (degree b)

theorem degree_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ (degree b) x :=
  (analyticAt_log hx).neg.div_const

theorem power_analytic {u : ℝ} (hu : 0 < u) (hx : 0 < x) :
    AnalyticAt ℝ (fun z => x^degree b z) u := by
  simp only [Real.rpow_def_of_pos hx]
  exact (analyticAt_const.mul (degree_analytic b hu)).rexp'

theorem degree_at (hb : 1 < b) (Δ : ℝ) : degree b (b^(-Δ)) = Δ := by
  rw [degree,Real.log_rpow (one_pos.trans hb),neg_mul,neg_neg,
    mul_div_cancel_right₀ _ (Real.log_pos hb).ne']

theorem character_at (hb : 1 < b) (ht : constantCoeff t = b^(-Δ)) (x : ℝ) :
    constantCoeff (character t b x) = x^Δ := by
  rw [character,initial,ht,degree_at b hb]

theorem dimension_at (hb : 1 < b) (ht : constantCoeff t = b^(-Δ)) :
    constantCoeff (dimension t b) = Δ := by
  rw [dimension,initial,ht,degree_at b hb]

theorem one : character t b 1 = 1 := by
  simp only [character,Real.one_rpow,of_const,map_one]

theorem product (ht : 0 < constantCoeff t) (hx : 0 < x) (hy : 0 < y) :
    character t b (x*y) = character t b x * character t b y := by
  simp only [character,Real.mul_rpow hx.le hy.le]
  exact mul t (power_analytic b ht hx) (power_analytic b ht hy)

theorem inverse_radix (hb : 1 < b) (ht : 0 < constantCoeff t) :
    character t b b⁻¹ = t := by
  refine (congr t (f := fun u => (b⁻¹)^degree b u) (g := fun x => x) ?_).trans (identity t)
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [Real.rpow_def_of_pos (inv_pos.mpr (one_pos.trans hb)),Real.log_inv,
    degree,neg_div,neg_mul_neg,mul_div_cancel₀ _ (Real.log_pos hb).ne',Real.exp_log hu]

theorem scaled (hb : 1 < b) (ht : 0 < constantCoeff t) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    character t b ((b⁻¹)^n*x) = t^n * character t b x := by
  have hp := one_pos.trans hb
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,product t b ht (inv_pos.mpr hp) (by positivity),
      inverse_radix t b hb ht,ih,mul_assoc]

theorem unit (hx : 0 < x) : IsUnit (character t b x) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,character,initial]
  exact (Real.rpow_pos_of_pos hx _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Power
end
