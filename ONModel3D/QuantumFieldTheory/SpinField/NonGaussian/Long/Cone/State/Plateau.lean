module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Potential

/-! A plateau for the terminal vertices and its translates averaged by the limiting endpoint measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Height.Wave (Space)
open scoped Topology ENNReal

variable {s : ℝ} {x y : Space} {h : Measure Space} {f g : Space → ℝ}

def plateau (s : ℝ) (x : Space) : ℝ := ramp (s+1-‖x‖)

theorem plateau_one (h : ‖x‖ ≤ s) : plateau s x = 1 := ramp_one (by linarith)
theorem plateau_zero (h : s+1 ≤ ‖x‖) : plateau s x = 0 := ramp_zero (by linarith)
theorem plateau_mem (s : ℝ) (x : Space) : 0 ≤ plateau s x ∧ plateau s x ≤ 1 := ramp_mem _

theorem plateau_lipschitz (s : ℝ) : LipschitzWith 1 (plateau s) := by
  have hn : LipschitzWith 1 (fun x : Space => s+1-‖x‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm,show s+1-‖x‖-(s+1-‖y‖) = ‖y‖-‖x‖ by ring,
      norm_sub_rev]
    exact abs_norm_sub_norm_le y x
  have hh := ramp_lipschitz.comp hn
  rw [one_mul] at hh
  exact hh

theorem plateau_window (s : ℝ) : Window (plateau s) (s+1) :=
  ⟨(plateau_lipschitz s).continuous,fun x => (plateau_mem s x).1,
    fun _ hx => plateau_zero hx.le⟩

theorem shifted_integrable [IsFiniteMeasure h] (s : ℝ) (y : Space) :
    Integrable (fun x => plateau s (x-y)) h := by
  have hc : Continuous fun x => plateau s (x-y) :=
    (plateau_lipschitz s).continuous.comp (continuous_id.sub continuous_const)
  refine Integrable.of_bound hc.aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (plateau_mem ..).1]
  exact (plateau_mem ..).2

theorem smear_mem [IsFiniteMeasure h] (hh : h Set.univ ≤ 1) (s : ℝ) (y : Space) :
    0 ≤ smear (plateau s) h y ∧ smear (plateau s) h y ≤ 1 := by
  refine ⟨integral_nonneg fun x => (plateau_mem ..).1,?_⟩
  refine (integral_mono (shifted_integrable s y) (integrable_const 1)
    fun x => (plateau_mem ..).2).trans ?_
  rw [integral_const,smul_eq_mul,mul_one]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hh)

theorem smear_lipschitz [IsFiniteMeasure h] (hh : h Set.univ ≤ 1) (s : ℝ) :
    LipschitzWith 1 (smear (plateau s) h) := by
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [NNReal.coe_one,one_mul,Real.dist_eq,smear,smear,
    ← integral_sub (shifted_integrable s y) (shifted_integrable s z)]
  have hb : ∀ᵐ x ∂h, ‖plateau s (x-y) - plateau s (x-z)‖ ≤ dist y z := .of_forall fun x => by
    have hl := (plateau_lipschitz s).dist_le_mul (x-y) (x-z)
    rwa [NNReal.coe_one,one_mul,dist_sub_left,Real.dist_eq] at hl
  refine (norm_integral_le_of_norm_le_const hb).trans ?_
  refine mul_le_of_le_one_right dist_nonneg ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hh)

theorem smear_lower [IsFiniteMeasure h] {s t : ℝ} (hy : s+1+‖y‖ ≤ t) :
    (∫ x, plateau s x ∂h) ≤ smear (plateau t) h y := by
  refine integral_mono (by simpa using shifted_integrable (h := h) s 0) (shifted_integrable t y)
    fun x => ?_
  rcases le_total ‖x‖ (s+1) with hx|hx
  · refine (plateau_mem ..).2.trans_eq (plateau_one ?_).symm
    linarith only [norm_sub_le x y,hx,hy]
  exact (plateau_zero hx).trans_le (plateau_mem ..).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
