module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Edge

/-! The shell and the derivative bound are fixed before choosing
any configuration. Each old center retains its assigned speed on a
neighborhood, and the derivative excludes all protected balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Finset E} {x y z : E}

theorem gradient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ A > (0:ℝ), ∀ (S : Finset E) (y : E), ‖fderiv ℝ (cutoff S) y‖ ≤ A := by
  obtain ⟨A,hA⟩ := control E
  have hm := hA.nonneg
  refine ⟨A+(A^2+A)+1,by positivity,fun S y => ?_⟩
  refine (norm_fderiv_le_of_lip' ℝ (show 0 ≤ A+(A^2+A) by positivity) ?_).trans
    (le_add_of_nonneg_right zero_le_one)
  filter_upwards [hA.local_bound S y] with z hz
  rw [Real.norm_eq_abs,← dist_eq_norm]
  exact hz

theorem support_gradient (S : Finset E) :
    Function.support (fderiv ℝ (cutoff S)) ⊆
      region E ∩ {y | Admits fraction S y} := by
  intro y hy
  exact ⟨Classical.byContradiction fun h => hy (gradient_outside h S),Classical.byContradiction fun h => hy (cutoff_zero h)⟩

theorem near_site (hx : x ∈ S) :
    cutoff S =ᶠ[𝓝 x] fun _ => base x :=
  cutoff_constant hx ((dist_self x).trans_lt (mul_pos fraction_pos (radius_pos S x)))

theorem bottom (S : Finset E) :
    cutoff S =ᶠ[𝓝 (0:E)] fun _ => 0 := by
  filter_upwards [Metric.ball_mem_nhds (0:E) (by norm_num : (0:ℝ)<59)] with y hy
  rw [Metric.mem_ball,dist_zero_right] at hy
  exact inside hy.le S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
