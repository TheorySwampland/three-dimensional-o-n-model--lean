module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Definition
import Mathlib.Tactic.Linarith

/-! A short time translation places a thinner neighborhood of the
zero-time patch strictly above the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation

open Set Metric QFTInfra.Foundation

/-- The open neighborhood of the lifted patch restricted to strictly positive time. -/
def positiveTube (K : Set ℂ) (d : ℝ) : Set (Point 2) :=
  thickening d (planeLift '' K) ∩ {x | 0 < x 0}

theorem positiveTube_mono (K : Set ℂ) {d e : ℝ} (h : d ≤ e) :
    positiveTube K d ⊆ positiveTube K e :=
  inter_subset_inter (thickening_mono h _) Subset.rfl

/-- Translation by the given amount along the positive time coordinate. -/
def timeStep (s : ℝ) : Point 2 := ![s,0,0]

theorem timeStep_zero : timeStep 0 = 0 := by
  funext i
  fin_cases i <;> rfl

theorem continuous_timeStep : Continuous timeStep := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_id
  · exact continuous_const
  · exact continuous_const

private theorem timeStep_norm (s : ℝ) (hs : 0 ≤ s) : ‖timeStep s‖ ≤ s := by
  apply (pi_norm_le_iff_of_nonneg hs).mpr
  intro i
  fin_cases i <;> simp [timeStep,Real.norm_eq_abs,abs_of_nonneg hs,hs]

theorem shifted_subset {K : Set ℂ} {s d : ℝ} (hs : 0 < s) (hfit : s+s/2 ≤ d)
    {x : Point 2} (hx : x-timeStep s ∈ thickening (s/2) (planeLift '' K)) :
    x ∈ positiveTube K d := by
  obtain ⟨_,⟨z,hz,rfl⟩,hclose⟩ := mem_thickening_iff.mp hx
  have htime := (dist_le_pi_dist (x-timeStep s) (planeLift z) 0).trans_lt hclose
  change dist (x 0-s) 0 < s/2 at htime
  rw [Real.dist_eq,sub_zero,abs_lt] at htime
  have hstep : dist x (x-timeStep s) ≤ s := by
    rw [dist_eq_norm,sub_sub_cancel]
    exact timeStep_norm s hs.le
  refine ⟨mem_thickening_iff.mpr ⟨planeLift z,mem_image_of_mem _ hz,?_⟩,?_⟩
  · exact ((dist_triangle x (x-timeStep s) (planeLift z)).trans_lt
      (add_lt_add_of_le_of_lt hstep hclose)).trans_le hfit
  · exact (show 0 < x 0 from by linarith only [htime.1,hs])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation
end
