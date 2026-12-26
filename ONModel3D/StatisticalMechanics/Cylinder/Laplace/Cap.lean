module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Normalization
public import ONModel3D.StatisticalMechanics.Cylinder.Laplace.Definition
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! Central projection on a fixed cap. Rescaling its tangent coordinates
leaves a bounded density on the full tangent space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace

open MeasureTheory Direction Rotor Chart
open FixedCenter.Large.Radial (area)

variable {N : ℕ+}

def cap (N : ℕ+) := {x : Spin N | 1/2 ≤ x.val 0}

def patch (N : ℕ+) := {y : Field N | 1/2 ≤ height y}

theorem measurable_cap (N : ℕ+) : MeasurableSet (cap N) :=
  measurableSet_le measurable_const
    ((PiLp.continuous_apply 2 _ (0 : Fin N)).comp continuous_subtypeVal).measurable

theorem measurable_patch (N : ℕ+) : MeasurableSet (patch N) :=
  measurableSet_le measurable_const (continuous_height N).measurable

theorem image_patch (N : ℕ+) : ray '' patch N = cap N := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change 1/2 ≤ (ray y).val 0
    rwa [ray_zero]
  intro hx
  change 1/2 ≤ x.val 0 at hx
  have hu : x ∈ upper N := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx
  refine ⟨ratio x,?_,ray_ratio hu⟩
  change 1/2 ≤ height (ratio x)
  rwa [← ray_zero,ray_ratio hu]

def density (t : ℝ) : Field N → ℝ :=
  (patch N).indicator (fun y => height y ^ N.val * Real.exp (t * (height y - 1)))

def scaled (t : ℝ) (a : Field N) : ℝ := density t ((Real.sqrt t)⁻¹ • a)

theorem measurable_scaled (N : ℕ+) (t : ℝ) : Measurable (scaled (N := N) t) := by
  have ht := continuous_height N
  have hc : Continuous fun y : Field N =>
      height y ^ N.val * Real.exp (t * (height y - 1)) :=
    (ht.pow _).mul (continuous_const.mul (ht.sub continuous_const)).rexp
  exact (hc.measurable.indicator (measurable_patch N)).comp
    ((continuous_id (X := Field N)).const_smul (Real.sqrt t)⁻¹).measurable

theorem integral_density (N : ℕ+) (t : ℝ) :
    (∫ a : Field N, density t a) =
      area N * (∫ x in cap N, angular t (north N) x ∂sphereLaw N) := by
  rw [density,integral_indicator (measurable_patch N),← image_patch,
    ← smul_eq_mul,integral_ray (measurable_patch N)]
  simp only [angular_north,ray_zero,smul_eq_mul]

theorem integral_scaled (N : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    (∫ a : Field N, scaled t a) =
      area N * (t ^ Shape.d N * (∫ x in cap N, angular t (north N) x ∂sphereLaw N)) := by
  unfold scaled
  rw [Measure.integral_comp_inv_smul_of_nonneg _ _ (Real.sqrt_nonneg t),
    finrank_field, Shape.sqrt_pow N ht,smul_eq_mul,integral_density,mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Laplace
end
