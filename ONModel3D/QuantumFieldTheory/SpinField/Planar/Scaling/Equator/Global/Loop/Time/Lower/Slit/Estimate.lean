module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Slit.Curve

/-! Classical and quantum estimates for a thin planar graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

def Complete (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Curve) : Prop :=
  ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
    ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ J P Q : Finset Site, Flat J → Flat P →
      (∀ x ∈ P, spot ω x ∈ Column f w r) →
      (∀ x : Site, x 0 = 0 → ∀ y ∈ P, ‖x - y‖ ≤ s*r → x ∈ J ∨ spot ω x ∈ Column f w r) →
      (∀ x ∈ P, ∀ y ∈ Q, s*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ ε

def Island (f : Curve) : Prop :=
  ∀ s δ : ℝ, 0 < s → 0 < δ → ∃ w : ℝ, 0 < w ∧ ∀ᶠ r : ℝ in atTop,
    ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ᶠ n in atTop, ∀ M X : Finset Sweep.Site,
      M ⊆ Plane.layer n → X ⊆ Plane.layer n \ M →
      (∀ i ∈ X, position ω i ∈ Column f w r) →
      (∀ i ∈ Plane.layer n, ∀ j ∈ X, ‖position ω i - position ω j‖ ≤ s*r → i ∈ M ∪ X) →
        Plane.record n M X ≤ δ

/-- Only planar readings in a bounded part of the lattice are used in the
unmeasured estimate. The radius can range over the chosen refinement. -/
def Thin (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Curve)
    (U : Ultrafilter ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ s ε : ℝ, 0 < s → 0 < ε → ∃ w : ℝ, 0 < w ∧ ∀ᶠ i in U,
    ∀ ω : Circle × ℂ, ω.2 ∈ cell → ∀ P Q : Finset Site, Flat P → Flat Q →
      (∀ x ∈ P, spot ω x ∈ Column f w (R i)) →
      (∀ y ∈ Q, ‖y‖ ≤ 8 * R i) →
      (∀ x ∈ P, ∀ y ∈ Q, s*R i ≤ ‖x - y‖) → Layer.cmi ν ∅ P Q ≤ ε

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
