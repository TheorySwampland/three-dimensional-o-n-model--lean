module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Across

/-! First entrance of the distinguished positive label. Stop before
the first holding time at the double charge or at the intact set.
The remaining insertion retains both negative labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open Thermal.Length.Arrival Thermal.Length.Weak
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (S H : Finset V) (x v : V) {t : ℝ}

def stop (x : V) (H : Finset V) : Option V → Prop :=
  gate (fun y => y = x ∨ y ∈ H)

def remainder (ht : 0 ≤ t) : ℝ≥0∞ :=
  enter (ghost g S ht) 1 (some v) (stop x H)
    (fun j r => if j = some x then 0 else
      ENNReal.ofReal (four (ghost g S ht) j none (some x) (some x) r))

omit [Fintype V] [DecidableEq V] in
theorem stop_root : stop x H (some x) := Or.inl rfl

omit [Fintype V] [DecidableEq V] in
theorem stop_mem {i : V} (hi : i ∈ H) : stop x H (some i) := Or.inr hi

omit [Fintype V] [DecidableEq V] in
theorem stop_ghost : stop x H none := trivial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
end
