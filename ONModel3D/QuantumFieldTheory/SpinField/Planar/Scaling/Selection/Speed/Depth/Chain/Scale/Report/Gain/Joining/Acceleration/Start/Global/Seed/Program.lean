module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reversal

/-! Single-row support, permutation, parity and disjoint-union identities for the physical spherical menu. Each comparison uses the same terminal cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {a θ : Wide} {B α : ℝ}
local notation "Y" => Cell n
local notation "W" => Surface.State (Cell n) Unit M n
local notation "L₀" => Kernel (Cell n) Unit M n
local notation "σ" => 1/(n:ℝ)
local notation "used" => (fun w : W => Finset.card (Activation.Label.seen (Prod.fst w)))

open Pressure.Convolution (inventory)
open Pressure.Grid.Orbit (mirror)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

def columnAt (ha : M.loss ≤ a.val) (L : Y → L₀)
    (p : Y) (i : ℕ) (w : W) :=
  erase M n a ha (Surface.charge a w • L p a i w)

def scalar (M : Model F) (r : ℝ) (f : Graph) :=
  Pressure.Convolution.project M r (M.raw r f)

structure Program (a θ : Wide) (B : ℝ) (L : Cell n → Kernel (Cell n) Unit M n)
    (r A : ℝ) : Prop extends Rule a θ B L where
  size : 0 < n
  loss : M.loss ≤ a.val
  distance : 0 ≤ A
  test : ∀ p u i f, Measurable fun w => N.eval _ (L p u i w) f
  change : ∀ p, Natural a θ (L p)
  permute : ∀ p i (w w' : W), Located w → Located w' → w.1.seen = w'.1.seen →
    inventory w.2.val = inventory w'.2.val →
    Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (columnAt loss L p i w) =
      Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (columnAt loss L p i w')
  spin : ∀ p i (w : W), Located w →
    Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (neg (columnAt loss L p i w)) =
      polarity negative w.2.val.word •
        Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (columnAt loss L p i w)
  turn : ∀ (p : Y) i (w w' : W), Located w → Located w' → mirror w.1.seen = w'.1.seen →
    w.2.val.mirror = w'.2.val →
    Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r
      (reflect (columnAt loss L p i w)) =
      Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r
        (columnAt loss L p.mirror i w')
  separate : ∀ p i (x y w : W), Located x → Located y → Located w →
    (Pressure.Geometry.contact n A distance).Apart (insert p x.1.seen) y.1.seen →
    w.1.seen = x.1.seen ∪ y.1.seen →
    inventory w.2.val = inventory x.2.val + inventory y.2.val →
    Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (columnAt loss L p i w) =
      Pressure.Convolution.lift M (Pressure.Grid.Reading.step_pos size) r (columnAt loss L p i x) *
        scalar M r y.2.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
