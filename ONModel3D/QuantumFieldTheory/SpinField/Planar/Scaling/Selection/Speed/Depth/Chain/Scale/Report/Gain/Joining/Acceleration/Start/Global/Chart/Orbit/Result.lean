module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Orbit.Both

/-! Install both exact physical symmetries without changing the terminal reading, the support condition or the measured bound. -/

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

variable {r A : ℝ} {hA : 0 ≤ A} {hn : 0 < n} {hθ : M.loss ≤ θ.val}
    {R : Rows M n}

theorem symmetrize (T : ℕ → Table.Map V)
    (hm : ∀ p i f, Measurable fun g => N.eval _ (R p i g) f)
    (hr : Retains R) (hb : Paid η θ B R) (hc : Localized hθ hn r A hA R)
    (he : Balances θ T R)
    (hs : ∀ j (x : V), T j x = polarity negative x.val.word * T j x)
    (ht : ∀ j (x y : V), x.val.mirror = y.val → T j x = T j y) :
    ∃ S : Rows M n, (∀ p i f, Measurable fun g => N.eval _ (S p i g) f) ∧
      Retains S ∧ Paid η θ B S ∧ Compatible hθ hn r A hA S ∧ Balances θ T S := by
  have u : Orbit.Arrow η B hθ hn r A hA T R := ⟨hm,hr,hb,hc,he⟩
  have v := u.both hs ht
  exact ⟨Orbit.full R,v.tested,v.support,v.bound,Orbit.local_full v.localize,v.balance⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
