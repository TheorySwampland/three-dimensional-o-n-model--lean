module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Exit
public import Mathlib.MeasureTheory.Constructions.Pi

/-! One independent first failure for every candidate, including
candidates discarded by the true-spin experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site} {i : ℕ}

abbrev Stops (U : Finset Site) := ↥(t.B U) → t.StopIndex

def exits (U : Finset Site) : Measure (t.Stops U) :=
  Measure.pi fun _ => t.firstExit.toMeasure

instance exits_probability (U : Finset Site) : IsProbabilityMeasure (t.exits U) := by
  unfold exits
  infer_instance

def alive (i : ℕ) (z : t.Stops U) := univ.filter fun b => i ≤ (z b).val

theorem mem_alive (b : ↥(t.B U)) (z : t.Stops U) :
    b ∈ t.alive i z ↔ i ≤ (z b).val := by simp [alive]

theorem alive_mono (z : t.Stops U) : Antitone fun i => t.alive i z :=
  fun _ _ hij _ hb => (t.mem_alive ..).mpr (hij.trans ((t.mem_alive ..).mp hb))

theorem alive_zero (z : t.Stops U) : t.alive 0 z = univ := by
  ext b
  simp [t.mem_alive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
