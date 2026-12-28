module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Increment
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral

/-! The increment has scale-independent total cost in three dimensions.
Only finite-dimensional Haar scaling is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {c r : ℝ}

def profile (z : E) : ℝ := ((1 + ‖z‖)^4)⁻¹

omit [FiniteDimensional ℝ E] in
theorem bump_eq (y : E) (hr : 0 < r) :
    (fun z : E => bump c r (dist y z)) =
      fun z => (243/c/r^3) * profile (r⁻¹ • (z-y)) := by
  funext z
  rw [bump,dist_comm,dist_eq_norm,profile,norm_smul,Real.norm_of_nonneg (by positivity)]
  have h : 0 < r + ‖z-y‖ := by positivity
  have he : 1 + r⁻¹ * ‖z-y‖ = (r + ‖z-y‖)/r := by field_simp
  rw [he]
  field_simp

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem profile_integrable (hd : finrank ℝ E = 3) : Integrable profile μ := by
  have h := integrable_one_add_norm (μ := μ)
    (show (finrank ℝ E : ℝ) < 4 by norm_num [hd])
  refine h.congr (.of_forall fun z => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity),profile]
  norm_cast

theorem bump_integrable (hd : finrank ℝ E = 3) (c : ℝ) (hr : 0 < r) (y : E) :
    Integrable (fun z : E => bump c r (dist y z)) μ := by
  rw [bump_eq y hr]
  exact (((profile_integrable (μ := μ) hd).comp_smul (inv_pos.mpr hr).ne').comp_sub_right y).const_mul _

def cost (μ : Measure E) (c : ℝ) := 243/c * ∫ z, profile z ∂μ

theorem bump_cost (hd : finrank ℝ E = 3) (c : ℝ) (hr : 0 < r) (y : E) :
    (∫ z, bump c r (dist y z) ∂μ) = cost μ c := by
  rw [bump_eq y hr, integral_const_mul,
    integral_sub_right_eq_self (μ := μ) (fun z => profile (r⁻¹ • z)) y,
    Measure.integral_comp_inv_smul_of_nonneg _ profile hr.le,hd,smul_eq_mul,cost]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
