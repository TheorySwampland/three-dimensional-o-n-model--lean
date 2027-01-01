module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Window

/-! All uses of the ordinary expansion share its actual response and the original law at each integer layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby

structure Inputs {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    (l : Filter ℕ) (N : ℕ → ℕ) (K : Channel (width m) A)
    (β : Group3 →* Equiv.Perm A) (q : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) :
    Prop where
  production : TreeJet.Production l N K U
  internal : Expense.Internal l N β U
  respects : Respects β K
  baseline : ∀ s i, TreeJet.Baseline U s i
  consistent : ∀ s i, TreeJet.Consistent U s i
  base : ∀ s i S, Profile.base ∘ Profile.test U s i (S := S) = Meet.Mixing.mean (q s i) S
  bounded : ∀ i S x, Meet.BoundedCoeff l (U i S x)
  forward : Forward l N K U
  shifted : Shifted l N U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
