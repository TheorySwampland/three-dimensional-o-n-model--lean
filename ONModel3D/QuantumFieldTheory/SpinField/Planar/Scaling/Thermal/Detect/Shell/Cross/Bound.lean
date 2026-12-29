module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Prepared

/-! The finite-box estimate for the six-arm cross, at every coupling below
the critical one. -/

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

theorem prediction_le [Coupling β] (h : Frame n w) {A d : ℝ} (hc : Costs β n (w-2) A)
    (he : Delete.Estimates β n w 108 (1/4) ε) (hd : 0 ≤ d)
    (hf : Continuous X) (hx : DependsOn X (box (scale n - 1) : Set Site))
    (ht : Joint.Products β (volume (n/2) w) (output (n/2) w) (prepared β n X) d) :
    prediction β X n ≤ A * Real.sqrt (d * A^19 * prediction β X (scale n)) +
      ε * prediction β X (scale n) := by
  have hw := h.wide
  have hn := h.short
  have h₀ : scale n < n := by unfold scale; omega
  obtain ⟨hp, hs⟩ := Frame.prepared_local h hf hx
  rw [← prediction_resample (.of_continuous hf) (show scale n - 1 < n by omega)]
  refine wall_test (by omega) hp
    (hs.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))) ?_
  intro H hh hu hb
  let o : ↥(box (4*n)) := ⟨0, mem_box_norm.mpr (by simp)⟩
  have hcap := Frame.open_bound h hc o hp hs hh hu hb
    (ε := Real.sqrt (d * A^19 * prediction β X (scale n))) fun Z hZ hdep hbound =>
      Real.le_sqrt_of_sq_le (Frame.square_prepared h hc hd hf hx hZ hdep hbound ht)
  have hside := side_estimate h o he hp hs hh hu hb
  rw [prepared_mass n hf] at hside
  exact le_add_of_sub_left_le ((sub_le_sub_left (le_trans (le_abs_self _) hcap) _).trans
    (le_trans (le_abs_self _) hside))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
