module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Scale

/-! The measured and base rows of one analytic evolution on the entire
refined sphere. The price and parameter are the same at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network Network.Flow
open Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Acceleration.Start
open Equator.Rigid (normalizedKernel)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    {l : Grade.Gain F o} {book : Mark.Book κ} {μ : Wide} {C A Δ : ℝ}

def label (n : ℕ) (S : Finset (Fin (Atlas.count n))) : Activation.Label (Cell n) Unit :=
  ⟨S.image (Atlas.number n),fun _ => ()⟩

structure Evolution (Q : FieldLaw 2) (M : Model F) (t : Grade.Raw l book μ C A Δ)
    (n : ℕ) (a θ : Wide) (B α : ℝ) where
  L : Cell n → Global.Kernel (Cell n) Unit M n
  R : Global.Reading (Cell n) Unit M n
  T : Table.Map (Surface.State (Cell n) Unit M n)
  D : Module.End ℝ (κ → ℝ)
  bound : Global.Bound a θ (Fintype.card (Cell n)) B (fun w i x => ∑ p, L p w i x)
  natural : Global.Natural a θ (fun w i x => ∑ p, L p w i x)
  scaled : Global.Scaled a θ R
  velocity : Global.Velocity a θ (fun w i x => ∑ p, L p w i x) R
  small : |α| * Global.Bound.rate B a θ < 1
  series : HasSum (fun k => α^k • R a k) T
  summable : Summable fun k => ‖α^k • R a k‖
  actual : ∀ w, Surface.charge a w * T w = Mixed.Magnetic.Raw.globalAt t M w.2.val
  base : ∀ w, Surface.charge θ w * R θ 0 w =
    w.2.val.value (Graph.chosen M.guard F.ratio.val w.2.val) book
      (Grade.law (normalizedKernel Q) Δ) D F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
