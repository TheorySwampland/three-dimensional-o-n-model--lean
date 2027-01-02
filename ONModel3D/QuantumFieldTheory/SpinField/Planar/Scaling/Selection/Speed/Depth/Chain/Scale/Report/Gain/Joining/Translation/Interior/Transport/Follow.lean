module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Reprice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Motion

/-! Move every retained letter along the real arc. Changes of width are compatible with the derivative of the terminal chart as well as with its value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory Filter
open Acceleration.Start.Transfer
open Acceleration.Support (Fiber Space Carrier)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {u v r : ℝ} {X Y V : Finset Site}
    {a β χ θ : Wide} {P Q : ℝ} {l : List ↥V}
    {Z₀ : ∀ i : ↥V, ℝ → Space G v r {i.val}}
    (gU : ∀ i, Band.Motion P Q (Z₀ i))
    {f g : ℝ → Table.Map (Fiber G u r X)} (hf : AnalyticAt ℝ f 0) (h₁ : AnalyticAt ℝ g 0)
    (he : ∀ t, ∀ w : Fiber G u r X,
      Slot.price G a.val w.val * f t w = Slot.price G β.val w.val * g t w)

local notation "Obs" => Table.Map (Fiber G u r X)
set_option maxHeartbeats 1600000

def together (Z₀ : ∀ i : ↥V, ℝ → Space G v r {i.val}) (t : ℝ) (i : ↥V) :=
  Z₀ i t

def follow (a χ : Wide) (Z₀ : ∀ i : ↥V, ℝ → Space G v r {i.val}) (l : List ↥V)
    (f : ℝ → Obs) (t : ℝ) := collect a χ (together Z₀ t) l (f t)

include gU in
theorem together_analytic (i : ↥V) :
    AnalyticAt ℝ (fun t => together Z₀ t i) 0 :=
  (gU i).original.represented.analyticAt

include gU hf in
theorem follow_analytic (a χ : Wide) (l : List ↥V) :
    AnalyticAt ℝ (follow a χ Z₀ l f) 0 :=
  collect_analytic a χ (together_analytic gU) hf l

include hf h₁ he in
theorem chart_velocity :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ w : Fiber G u r X,
      Slot.price G a.val w.val * deriv f t w = Slot.price G β.val w.val * deriv g t w := by
  filter_upwards [hf.eventually_analyticAt,h₁.eventually_analyticAt] with t ht ht' w
  have h := ((Table.eval w).hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).const_mul
    (Slot.price G a.val w.val)
  have h' := ((Table.eval w).hasFDerivAt.comp_hasDerivAt t ht'.differentiableAt.hasDerivAt).const_mul
    (Slot.price G β.val w.val)
  exact h.unique (h'.congr_of_eventuallyEq (Eventually.of_forall fun s => he s w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
