module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Penalty

/-! The local comparison on the original graph, after leaving a
neighborhood of the tested cube free of the time penalty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open MeasureTheory Finset
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (History freeGraph)
open NonGaussian.Relative (clock)
open Record.Contact (around)

variable {Λ : Finset Site}

def touches (A : Finset Site) : Set (History ↥Λ) :=
  {h | ∃ x ∈ Mesh.visited (h 0), x.val ∈ A}

theorem measurable_touches (A : Finset Site) :
    MeasurableSet (touches (Λ := Λ) A) :=
  (Mesh.measurable_visited {s : Finset ↥Λ | ∃ x ∈ s, x.val ∈ A}).preimage
    (measurable_pi_apply 0)

/-- The protected hit estimate. The outer radius and the constant
are independent of the endpoints, the volume and the time parameter. -/
def Protected (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : ℕ) (K : ℝ) : Prop :=
  ∀ (i : ℕ) {Λ U : Finset Site} (z : Site) (f : Site → ↥Λ),
    (∀ x ∈ U, (f x).val = x) → around z (L*2^i) ⊆ U →
    ∀ a b : ↥Λ, a.val ∉ around z (L*2^i) → b.val ∉ around z (L*2^i) →
    ∀ t : ℝ, 0 ≤ t →
    let μ := NonGaussian.Bridge.Occupation.law (freeGraph betaChi_pos.le Λ) a b
    let V := around z (L*2^i)
    Mesh.unit ν (2^i) * (∫ h in touches (around z (2^i)), weight (clock f) U t h ∂μ) ≤
      K * marked μ (clock f) (U \ V) V t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
end
