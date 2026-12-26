module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Estimate
import Mathlib.Tactic

/-! For a fixed unit vector, the averaged displacement is at most two
and tends to zero by continuity at the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Filter Restriction
open Character (haar)
open scoped Topology

variable {N : ℕ+}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Representation ℂ (H N) W}

def cost (U : Representation ℂ (H N) W) (w : W) (n : ℕ) :=
  ∫ h, Smoothing.kernel N n h * ‖w - U h w‖ ∂haar (H N)

theorem cost_nonneg (U : Representation ℂ (H N) W) (w : W) (n : ℕ) :
    0 ≤ cost U w n :=
  integral_nonneg fun h => mul_nonneg (Smoothing.kernel_nonneg n h) (norm_nonneg _)

variable (hU : ∀ w, Continuous (fun h => U h w)) (hn : ∀ h w, ‖U h w‖ = ‖w‖)
  {w : W} (hw : ‖w‖ ≤ 1)

include hn hw in
theorem uniform_displacement (h : H N) : ‖w - U h w‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [hn]; linarith only [hw])

include hU hn hw

theorem cost_bound (n : ℕ) : cost U w n ≤ 2 := by
  have h := cost_le n (N := N) MeasurableSet.univ (by norm_num : (0:ℝ) ≤ 2)
    (f := fun g => ‖w - U g w‖) (continuous_const.sub (hU w)).norm
    (fun g _ => uniform_displacement hn hw g) (uniform_displacement hn hw)
  simpa [cost] using h

theorem cost_zero : Tendsto (cost U w) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := {g : H N | ‖w - U g w‖ < ε / 4}
  have ho : IsOpen B := isOpen_lt (continuous_const.sub (hU w)).norm continuous_const
  have hδ : 0 < ε / 4 := by positivity
  have h1 : 1 ∈ B := by simpa [B] using hδ
  filter_upwards [Smoothing.concentrate ho h1 hδ] with n hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg U w n)]
  refine (cost_le n ho.measurableSet hδ.le (f := fun g => ‖w - U g w‖)
    (continuous_const.sub (hU w)).norm (fun _ h => le_of_lt h)
    (uniform_displacement hn hw)).trans_lt ?_
  linarith only [hn', hε]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
