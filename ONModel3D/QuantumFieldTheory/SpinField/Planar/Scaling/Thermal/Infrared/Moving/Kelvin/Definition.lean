module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Response.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Scale

/-! The plain angular sample and its physical test. Composing two
Kelvin actions supplies the cylindrical weight on a punctured window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (position)
open Stress.Geometry
open Stress.Shear.Net.Quadrature (tile)
open Stress.Insertion.Radial.Buffer (mass)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts Valid)
open Uniqueness.Rank.Radial.Angular
open Uniqueness.Rank.Radial.Angular.Lattice (Angle)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Replica.Matching (charge)

variable {n : ℕ} {g : Fin n → RealTest}

def plain (a b : Spacing) (q : Fin n → Bool) (y : Config 2 n) : Angle :=
  b.val ^ n • Lattice.test (charge q (tile a ∘ y))

def massWindow (Δ : ℝ) (f : RealTest) : RealTest :=
  kelvin Δ (kelvin (Δ/2) f)

def round (a : Spacing) (x : Point 2) := position a (tile a x)

def smear (a b : Spacing) (q : Fin n → Bool) (g : Fin n → RealTest) : Angle :=
  ∫ y : Config 2 n, (∏ j, g j (round a (y j))) • plain a b q y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
