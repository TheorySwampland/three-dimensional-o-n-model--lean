module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Coarse

/-! At each level a state supplies one graph for each occupied
support. Evaluation is linear after disjoint products are formed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

structure Layer (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  X : Type
  H : Gas X
  S : Finset (Finset X)
  count : ℕ
  positive : 0 < count
  A : Type
  [ring : CommRing A]
  [algebra : Algebra ℂ A]
  read : A →ₗ[ℂ] ℂ
  graph : V → Finset X → A
  sign : V →L[ℝ] V

attribute [instance] Layer.ring Layer.algebra

namespace Layer

variable (g : Layer V)

def Z (x : V) : ℝ :=
  (g.read ((blocks g.H).partition (g.graph x) g.S)).re

def G := blocks g.H

abbrev Item := Atom (Finset g.X)

def pressure (a : V → Finset g.X → ℝ) (x : V) :=
  g.G.pressure (a x) g.S / g.count

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
