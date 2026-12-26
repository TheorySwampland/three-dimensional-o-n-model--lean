module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Frame
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic

/-! The gnomonic projection of the ordered rotation is tangent to the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction

theorem frame_deriv {l : List (Axis N)} (hl : l.Nodup) (i : Axis N) (hi : i ∈ l) :
    HasFDerivAt (𝕜 := ℝ) (frame l i) (ContinuousLinearMap.proj i) (0 : Field N) := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    by_cases h : i = j
    · subst i
      have hf := (smooth_frame l 0).differentiable one_ne_zero (0 : Field N)
      have hs := (hasFDerivAt_apply (𝕜 := ℝ) j (0 : Field N)).sin
      rw [funext (frame_entry j l hj)]
      simpa [frame_zero, Pi.mul_def] using hs.mul hf.hasFDerivAt
    rw [funext (frame_skip j l h)]
    exact ih hl ((List.mem_cons.mp hi).resolve_left h)

/-- Ordered tangent coordinates in the plane with zeroth coordinate one. -/
def projected (a : Field N) : Field N := ratio (point 1 a)

theorem projected_apply (a : Field N) (i : Axis N) :
    projected a i = frame (order N) i a / frame (order N) 0 a := by
  rw [projected, ratio, frame_apply, frame_apply]

theorem projected_zero (N : ℕ+) : projected (0 : Field N) = 0 := by
  rw [projected, point_zero, ratio_north]

theorem projected_smooth {a : Field N} (ha : point 1 a ∈ upper N) :
    ContDiffAt ℝ 1 projected a := by
  refine contDiffAt_pi.mpr fun i => ?_
  have hn : frame (order N) 0 a ≠ 0 := by
    rw [← frame_apply]
    exact ne_of_gt ha
  simp only [projected_apply]
  exact (smooth_frame (order N) i).contDiffAt.div
    (smooth_frame (order N) 0).contDiffAt hn

theorem projected_smooth_zero (N : ℕ+) : ContDiffAt ℝ 1 projected (0 : Field N) := by
  apply projected_smooth
  simp [point_zero, upper, north_apply]

theorem projected_entry_deriv (i : Axis N) :
    HasFDerivAt (𝕜 := ℝ) (fun a => projected a i) (ContinuousLinearMap.proj i) (0 : Field N) := by
  have hi := frame_deriv (order_nodup N) i (order_mem i)
  have hf := (smooth_frame (order N) 0).differentiable one_ne_zero (0 : Field N)
  have hg := hf.inv (by simp [frame_zero])
  simpa [Pi.mul_def, Pi.inv_def, projected_apply, frame_zero, i.property.ne',
    div_eq_mul_inv] using hi.mul hg.hasFDerivAt

theorem projected_deriv (N : ℕ+) :
    HasFDerivAt projected (ContinuousLinearMap.id ℝ (Field N)) (0 : Field N) := by
  have he : ContinuousLinearMap.id ℝ (Field N) =
      ContinuousLinearMap.pi (fun i : Axis N => ContinuousLinearMap.proj i) := by
    ext
    rfl
  rw [he]
  exact hasFDerivAt_pi.mpr projected_entry_deriv

theorem projected_strict (N : ℕ+) :
    HasStrictFDerivAt projected (ContinuousLinearMap.id ℝ (Field N)) (0 : Field N) :=
  (projected_smooth_zero N).hasStrictFDerivAt (projected_deriv N) one_ne_zero

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
