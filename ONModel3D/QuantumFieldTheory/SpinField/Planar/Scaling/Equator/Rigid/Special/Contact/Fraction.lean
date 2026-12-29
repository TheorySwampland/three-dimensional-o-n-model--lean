module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Network
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Measured

/-! Each positive fixed fraction of the terminal wall has bounded
logarithmic shift. The common time window thus pays all nine entries
with the same constant, chosen before the fraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Filter Stress.Fixed Selection.Observation.Estimate
open Peak.Wall (initial)
open Selection.Speed (spacing)
open Discrete (Raw)
open Discrete.Common (TensorWindow)

variable {ρ ξ : ℝ} {U : ℝ → Raw}

theorem log_fraction (hρ : 0 < ρ) (hξ : 0 < ξ) :
    ∀ᶠ t in atTop, |Real.log (initial ρ t) - t| ≤ 1*t^ξ := by
  filter_upwards [fraction_bounds hρ,(tendsto_rpow_atTop hξ).eventually_ge_atTop
    (max (-(Real.log (ρ/4))) (Real.log ρ))] with t hu ht
  have hr : 0 < (initial ρ t:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hu.1)
  have hl := Real.log_le_log (by positivity : 0 < ρ/4) hu.2.1
  have hh := Real.log_le_log (mul_pos (spacing t).property hr) hu.2.2
  simp only [spacing,Real.log_mul (Real.exp_pos _).ne' hr.ne',Real.log_exp] at hl hh
  rw [one_mul,abs_le]
  constructor
  · linarith only [hl,le_max_left (-(Real.log (ρ/4))) (Real.log ρ),ht]
  linarith only [hh,le_max_right (-(Real.log (ρ/4))) (Real.log ρ),ht]

theorem prediction_fraction (ht : TensorWindow U ξ) (hξ : 0 < ξ) :
    ∃ E : ℝ, 0 < E ∧ ∀ ρ > (0:ℝ), ∀ᶠ t in atTop,
      let r := initial ρ t
      ∀ i j, prediction (fun σ => U t σ i j) r ≤ E/(r:ℝ)^3 := by
  obtain ⟨B,hB⟩ := ht 1 one_pos
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left ..),fun ρ hρ => ?_⟩
  filter_upwards [hB,log_fraction hρ hξ,fraction_bounds hρ] with t hb hl hr
  intro r i j
  have h : 0 < r := (by decide : 0 < 2).trans_le hr.1
  rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr h) 3),mul_comm]
  exact (Discrete.Common.Stokes.tensor_entry (U t) h i j).trans ((hb _ hl).trans (le_max_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
