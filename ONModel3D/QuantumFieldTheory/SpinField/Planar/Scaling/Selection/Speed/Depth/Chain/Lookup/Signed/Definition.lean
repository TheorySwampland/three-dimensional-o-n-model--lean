module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Update

/-! A signed variation under one update with the chosen terminal
lookup. The variation and its image are measured at their own walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed

open Critical Filter MeasureTheory Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction (freeCube)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open UniqueCFT.Report (Law)
open NonGaussian (betaChi)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

def Shrinks {A I J : Type} [Fintype A] [Fintype I] [Fintype J] (ν : State) (ψ : RealTest) (f : I → RealTest) (e : Tag.Gain)
    (freq δ : ℝ) (u : J → RealTest) (m : ℕ) (z t η : ℝ)
    (D : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)) : Prop :=
  ∀ {l : ℕ} {P : Sensor (A × Tag.Bits) 0 l} {V : Ω → A × Tag.Bits → ℝ} {d : ℝ},
    Tag.Ready ν (1/2) 2 u m z t l → Admissible ν ψ e freq δ P →
    (∀ i a, Continuous fun σ => (P.read σ i).mass a) → Gain.Velocity l V d →
    let K := Lookup.update ψ f u m z D
    let L := combine m l
    let U := Gain.Private.wall L (Gain.Private.output m K P V)
    (∫ σ, ∑ a, |U σ a| ∂(freeCube (reference L)).toMeasure) ≤ η*d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Signed
end
