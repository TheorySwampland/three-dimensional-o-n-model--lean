module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Support

/-! Reduce the terminal symmetry and disjoint-union laws to the output measure of a single unlabelled physical insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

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

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Pressure.Convolution (inventory lift)
open Pressure.Grid.Reading (step_pos)
open Mark (negative)
open Mark.Orbit (polarity)
open Polarity (neg)
open Reflected (reflect)

def output (hθ : M.loss ≤ θ.val) (R : Rows M n) (p : Y) (i : ℕ) (g : V) :=
  untag hθ (R p i g)

structure Compatible (hθ : M.loss ≤ θ.val) (hn : 0 < n) (r A : ℝ) (hA : 0 ≤ A)
    (R : Rows M n) : Prop where
  permute : ∀ p i (x y : V), inventory x.val = inventory y.val →
    lift M (step_pos hn) r (output hθ R p i x) = lift M (step_pos hn) r (output hθ R p i y)
  spin : ∀ p i (x : V),
    lift M (step_pos hn) r (neg (output hθ R p i x)) =
      polarity negative x.val.word • lift M (step_pos hn) r (output hθ R p i x)
  turn : ∀ p i (x y : V), x.val.mirror = y.val →
    lift M (step_pos hn) r (reflect (output hθ R p i x)) =
      lift M (step_pos hn) r (output hθ R p.mirror i y)
  separate : ∀ p i (x y z : V) (S T : Finset Y), M.Valid Cell.center D S x.val →
    M.Valid Cell.center D T y.val →
    (Pressure.Geometry.contact n A hA).Apart (insert p S) T →
    inventory z.val = inventory x.val + inventory y.val →
    lift M (step_pos hn) r (output hθ R p i z) =
      lift M (step_pos hn) r (output hθ R p i x) * Seed.scalar M r y.val

theorem program {R : Rows M n} (hn : 0 < n) (ha : M.loss ≤ η.val) (ht : η.val ≤ θ.val)
    (r A : ℝ) (hA : 0 ≤ A) (hm : ∀ p i f, Measurable fun g => N.eval _ (R p i g) f)
    (hr : Retains R) (hb : Paid η θ B R) (hc : Compatible (ha.trans ht) hn r A hA R) :
    Seed.Program η θ B (kernel θ R) r A where
  toRule := rule hr hb
  size := hn
  loss := ha
  distance := hA
  test := fun p => tested θ R p (hm p)
  change := fun p => natural θ R p η
  permute := by
    intro p i x y _ _ _ he
    rw [untagged ha ht,untagged ha ht]
    exact hc.permute p i x.2 y.2 he
  spin := by
    intro p i x _
    rw [untagged ha ht]
    exact hc.spin p i x.2
  turn := by
    intro p i x y _ _ _ he
    rw [untagged ha ht,untagged ha ht]
    exact hc.turn p i x.2 y.2 he
  separate := by
    intro p i x y z hx hy _ hs _ he
    rw [untagged ha ht,untagged ha ht]
    exact hc.separate p i x.2 y.2 z.2 x.1.seen y.1.seen hx hy hs he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
