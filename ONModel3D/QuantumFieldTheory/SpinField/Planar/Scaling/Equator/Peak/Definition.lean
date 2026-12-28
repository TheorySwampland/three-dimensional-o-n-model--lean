module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Definition

/-! Endpoints of long visits to a neighbourhood of the fixed fields.
The inner integer interval is half open. Its right endpoint is the
time at which the final corrected potential is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

/-- The limiting potential cannot decrease between two fixed endpoints
when the time spent on either side in the same neighbourhood diverges. -/
def Nondecreasing (Y : ℝ → X) (F O : Set X) (m : X → ℝ) : Prop :=
  ∀ (p r : ℕ → ℕ) (L R : ℕ → ℝ) (P Q : X), P ∈ F → Q ∈ F →
    Tendsto L atTop atTop →
    (∀ᶠ i in atTop, p i ≤ r i ∧ ∀ s ∈ Icc (L i) (R i), Y s ∈ O) →
    Tendsto (fun i => (p i : ℝ) - L i) atTop atTop →
    Tendsto (fun i => R i - (r i : ℝ)) atTop atTop →
    Tendsto (fun i => Y (p i)) atTop (𝓝 P) →
    Tendsto (fun i => Y (r i)) atTop (𝓝 Q) →
    m P ≤ m Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
