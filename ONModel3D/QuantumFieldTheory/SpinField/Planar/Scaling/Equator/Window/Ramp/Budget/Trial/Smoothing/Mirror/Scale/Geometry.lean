module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin

/-! The two reference cubes and all smaller cubes have disjoint one-site margins
against the opposite cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale

open MeasureTheory StatisticalMechanics PhaseDiagram

variable {x y : Site} {R d : ℕ} {Λ : Finset Site}

theorem origin (h : neighborhood (box d) ⊆ Λ) :
    neighborhood (move 0 (box d)) ⊆ Λ := by
  have he : move 0 (box d) = box d := by
    ext z
    simpa using mem_move (Λ := box d) 0 z
  rwa [he]

theorem apart (hd : 1 ≤ d) (hl : R ≤ d) (hx : 4*d ≤ Prediction.gap x y) :
    Disjoint (neighborhood (move x (box R))) (move y (box R)) := by
  refine Finset.disjoint_left.mpr fun z ha hb => ?_
  have h₁ := Prediction.gap_le.mpr (Prediction.surround x _ ha)
  have h₂ := Prediction.gap_le.mpr hb
  rw [Prediction.gap_symm] at h₂
  have h₃ := Prediction.gap_triangle x z y
  omega

theorem gap (hx : 4 * (d:ℝ) ≤ ‖x‖) : 4*d ≤ Prediction.gap 0 x := by
  have h : (4:ℝ) * d ≤ (Prediction.gap 0 x:ℝ) := by
    rwa [Prediction.gap_cast, dist_zero_right]
  exact_mod_cast h

theorem inside (hl : R ≤ d) (hx : neighborhood (move x (box d)) ⊆ Λ) :
    move x (box R) ⊆ Λ :=
  (Relay.cube_inside x hl).trans ((subset_neighborhood _).trans hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Scale
end
