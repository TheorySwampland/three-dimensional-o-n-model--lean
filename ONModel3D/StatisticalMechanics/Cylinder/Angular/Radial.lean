module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Definition

/-! Multiplication by the radius removes the discontinuity in the chosen
direction at a vanishing layer mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

theorem continuousAt_unit {v : SpinSpace N} (hv : v ≠ 0) : ContinuousAt Frame.unit v := by
  rw [ContinuousAt,tendsto_subtype_rng,Frame.unit_val hv]
  have h : ContinuousAt (fun x : SpinSpace N => ‖x‖⁻¹ • x) v :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id
  refine h.tendsto.congr' ?_
  filter_upwards [eventually_ne_nhds hv] with x hx
  exact (Frame.unit_val hx).symm

theorem continuous_extension (w : C(Spin N,ℝ)) :
    Continuous (fun v : SpinSpace N => ‖v‖ * w (Frame.unit v)) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst v
    rw [ContinuousAt,norm_zero,zero_mul]
    refine squeeze_zero_norm (a := fun z => ‖z‖ * ‖w‖) ?_ ?_
    · intro z
      rw [norm_mul,norm_norm]
      exact mul_le_mul_of_nonneg_left (w.norm_coe_le_norm _) (norm_nonneg _)
    simpa using ((continuous_norm (E := SpinSpace N)).fun_mul
      (continuous_const (y := ‖w‖))).tendsto 0
  exact continuousAt_id.norm.mul (w.continuous.continuousAt.comp (continuousAt_unit hv))

def radial (L : ℕ+) (w : C(Spin N,ℝ)) : C(Layer N L,ℝ) :=
  ⟨fun s => ‖layerMean s‖ * w (normal s), (continuous_extension w).comp Direction.continuous_mean⟩

theorem radial_apply (w : C(Spin N,ℝ)) (s : Layer N L) :
    radial L w s = ‖layerMean s‖ * w (normal s) := rfl

theorem radial_bound (w : C(Spin N,ℝ)) (s : Layer N L) : ‖radial L w s‖ ≤ ‖w‖ := by
  rw [radial_apply,norm_mul,norm_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Direction.mean_norm _)).trans (w.norm_coe_le_norm _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
