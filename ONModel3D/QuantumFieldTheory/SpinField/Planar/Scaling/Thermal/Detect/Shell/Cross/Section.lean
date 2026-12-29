module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Open

/-! The cost of the outer caps of the cross. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {β : ℝ}

open Slide (Arm coord)

open XY.Current (internalBonds mem_internal internal_mono)

variable {n w v m : ℕ} {X H : Observable} {ε c : ℝ}

variable {u : ℕ} {x : Site}

theorem cap_cost (h : Frame n w) {p : ℕ} {A : ℝ} (hc : Costs β n p A)
    (hp : p ≤ w) :
    Cost β (volume (n/2) w) (unionOf (output (n/2) w)) (cap (n/2) w) A := by
  refine hc.bound _ _ _ (h.output_subset.trans h.ambient) fun x hx y hy hz => ?_
  have ha := gap_norm (section_band hy).2 (mem_box_norm.mp (section_band hx).1)
  have hb := (sub_le_iff_le_add.mp (ha.trans (mem_box_norm.mp hz)))
  have he : n/2 + 8*w ≤ p + (n/2 + 4*w) := by exact_mod_cast hb
  have := h.wide
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
