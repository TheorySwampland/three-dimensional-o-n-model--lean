module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Projection

/-! The true block test and its comparison on the first panel, before substituting the position of the moving detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {K : Channel (width m) A}

def pushTest (hc : Meet.Mixing.Interior K) (n : ℕ) (f : Reverse.Test A n) :
    Reverse.Test A (combine n m) :=
  fun y => ∑ z, (Meet.Taylor.kernel (Meet.Terminal.support hc n) y).mass z * f z

def Pushed (l : Filter ℕ) (a : ℕ → ℝ) (j : ℕ → ℕ) (hc : Meet.Mixing.Interior K)
    (R : ℕ → ℕ) (F : Jet.Laws A X S) : Prop :=
  ∀ k B M : ℕ, ∀ᶠ s in l, ∀ d ≤ k, ∀ x : X, ‖x‖ ≤ 1 →
    ∀ n ≤ ⌈Real.exp (B*window a s)⌉₊, ∀ f : Reverse.Test A n, (∀ u, |f u| ≤ 1) →
      |Window.evaluate (combine n m) (pushTest hc n f)
          ((measured_rows (Jet.row R F) (j s)).terms d (fun _ => x)) -
        Window.evaluate n f (following R F (j s) d (fun _ => x))| ≤ a s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
