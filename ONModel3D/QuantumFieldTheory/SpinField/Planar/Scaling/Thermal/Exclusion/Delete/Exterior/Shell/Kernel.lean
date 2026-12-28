module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Minor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Special

/-! Pull back the special conformal velocity in the third direction.
We keep all nine matrix entries, so no choice of a basis in the space
of traceless symmetric polarizations is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)

variable {S : Finset (Point 2)} {x y : Point 2} {A D t ρ : ℝ}

abbrev Entry := Fin 3 × Fin 3

def velocity (ρ : ℝ) (y : Point 2) : Point 2 := ρ⁻¹ • specialField y 2

def normal (S : Finset (Point 2)) (ρ t : ℝ) (y w : Point 2) : ℝ :=
  minor (fderiv ℝ base y) (fderiv ℝ (cutoff S) y) (velocity ρ y) t w

def kernel (S : Finset (Point 2)) (ρ t : ℝ) (y : Point 2) (j : Entry) : ℝ :=
  velocity ρ y j.1 * normal S ρ t y (axis j.2)

theorem base_eq : (base : Point 2 → ℝ) = cutoff ∅ := by ext; simp [cutoff]

theorem speed :
    ∃ D > (0:ℝ), ∀ y ∈ region (Point 2), ‖specialField y 2‖ ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Point 2) 75).exists_bound_of_continuousOn
    (special_smooth 2).continuous.continuousOn
  refine ⟨max D 1,zero_lt_one.trans_le (le_max_right ..),fun y hy =>
    (hD y ?_).trans (le_max_left ..)⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hy.2.le

theorem velocity_le (h : ‖specialField y 2‖ ≤ D) (hr : 0 < ρ) :
    ‖velocity ρ y‖ ≤ D / ρ := by
  rw [velocity,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
  exact div_le_div_of_nonneg_right h hr.le

theorem axis_le (j : Fin 3) : ‖axis (d := 2) j‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  by_cases h : k = j <;> simp [axis,h]

theorem zero_entry (h : fderiv ℝ (cutoff S) y = 0) (ρ t : ℝ) (j : Entry) :
    kernel S ρ t y j = 0 := by rw [kernel,normal,h,minor_zero,mul_zero]

theorem kernel_zero (h : ¬ Admits fraction S y) (ρ t : ℝ) (j : Entry) :
    kernel S ρ t y j = 0 := zero_entry (cutoff_zero h) ρ t j

theorem kernel_outside (h : y ∉ region (Point 2)) (S : Finset (Point 2)) (ρ t : ℝ)
    (j : Entry) : kernel S ρ t y j = 0 :=
  zero_entry (gradient_outside h S) ρ t j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
