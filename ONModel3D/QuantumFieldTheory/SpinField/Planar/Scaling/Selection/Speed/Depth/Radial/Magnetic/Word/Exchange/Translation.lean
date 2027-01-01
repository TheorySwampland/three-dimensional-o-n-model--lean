module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Crop

/-! Two uniform estimates for the same measured expansion at the neighboring scales of the magnetic comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Finset Real WordJet PowerSeries Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open StatisticalMechanics (move)
open Actual.Lattice (Close Compatible)
open TreeJet (late)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {l L : Filter ℕ} {N T j : ℕ → ℕ}
    {U : ℤ → Reference.Expansion ℕ A X}

def Shifted (l : Filter ℕ) (N : ℕ → ℕ) (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ k B : ℕ, ∀ M : ℝ, ∀ᶠ a in late l N, ∀ x : X, ‖x‖ ≤ 1 →
    ∀ S ⊆ box ⌈exp (B*(a.2:ℝ))⌉₊, ∀ v : Site, ‖v‖ ≤ exp (B*(a.2:ℝ)) →
    ∀ f : (↥S → A) → ℝ, (∀ w, |f w| ≤ 1) →
      testNorm k 1 (Profile.test U a.1 (-(a.2:ℤ)) f x -
        Profile.test U a.1 (-(a.2:ℤ))
          (fun y : ↥(StatisticalMechanics.move v S) → A =>
            f (crop (z := v) (W := S) Subset.rfl y)) x) ≤ exp (-M*a.2)

def Forward [MeasurableSpace A] (l : Filter ℕ) (N : ℕ → ℕ)
    (K : Channel (width m) A) (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ k B : ℕ, ∀ M : ℝ, ∀ᶠ a in late l N, ∀ x : X, ‖x‖ ≤ 1 →
    Survey.Advances K (U (-(a.2:ℤ))) (U (-(a.2:ℤ)+1)) a.1 x k
      ⌈exp (B*(a.2:ℝ))⌉₊ (exp (-M*a.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
