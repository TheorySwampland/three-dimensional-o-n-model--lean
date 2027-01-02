module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Grow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Applied
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Length

/-! Record the three actual observations used in a centered arm.
The reader in all three estimates is the original one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Graph.Measure (Agrees Contains Scope Mixed)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ}

def inside (F : Frame κ) (g : Sphere) (m : ℕ) (i : Fin F.ends.count) :=
  Flow.arm F.ratio F.ends.unit (F.ends.inner i) g m

structure Prices (F : Frame κ) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (k : ℕ) (Z : ℝ) (f : Flow.Family → Direction) (v : Flow.Family) (g : Sphere) (m : ℕ) : Prop where
  old : testNorm k 1 (observation b F L v - f v) ≤ Z
  alone : ∀ i, testNorm k 1 (observation b F L (inside F g m i) - f (inside F g m i)) ≤ Z
  attach : ∀ i, testNorm k 1 (observation b F L (Flow.join v (inside F g m i)) -
    f (Flow.join v (inside F g m i))) ≤ Z

def Access (t₀ : F.Tone) (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (O : Multiset Flow.Mark.Leg → Prop) (P : ℕ) (z : Point 2) (a : ℤ)
    (B : ℝ) (k : ℕ) (Z : ℝ) (f : Flow.Family → Direction) : Prop :=
  ∀ (v : Flow.Family), (v.1 ≠ 0 → ∃ t : F.Tone, Scope t₀ t z a v B) →
    ∃ L', Agrees L L' O P ∧ testNorm k 1 (observation b F L' v - f v) ≤ Z

def Previous (t₀ : F.Tone) (b : Book κ) (O : Multiset Flow.Mark.Leg → Prop)
    (Q : ℕ) (z : Point 2) (a : ℤ) (A : ℝ) (v : Flow.Family) : Prop :=
  v.1 ≠ 0 → ∃ (t : F.Tone) (ε : ℝ) (j : ℕ), Scope t₀ t z a v A ∧
    Contact.Valid b t ε j ∧ Contains (Mixed O Q) b t (Measure.unit F v) ε j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
