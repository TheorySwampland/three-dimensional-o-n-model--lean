module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Natural

/-! The single analytic physical chart gives a coherent reading in all orders, across different supports and widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Network Network.Flow Finset Filter
open Acceleration.Support (Fiber)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η : Wide} {r u c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ℓ : Filter ℝ} [ℓ.NeBot]
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def chart (r : ℝ) (η : Wide) (g : G.Tables) (y : ℝ → Table.Map G.Tone) : Tables G u r :=
  fun V a => Arc.coeff 0 (onChart hf hu r V η a g y)

theorem chart_zero (ha : AnalyticAt ℝ y 0) (hy : y 0 = G.slice g η.width)
    (r : ℝ) (V : Finset Site) (a : Wide) :
    chart hf hu r η g y V a 0 = onChart hf hu r V η a g y 0 :=
  Arc.zero (onChart_analytic hf hu g y r V η a hy ha)

theorem chart_coherent (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ) :
    Coherent η (chart hf hu r η g y) := by
  intro V L a b ha hb j w z he
  have h₁ := onChart_analytic hf hu g y r V η a e.right e.second
  have h₂ := onChart_analytic hf hu g y r L η b e.right e.second
  have hw := (marked_scalar (r := r) (X := V) hf hu e ha).filter_mono
    (hS.punctured.trans nhdsWithin_le_nhds)
  have hz := (marked_scalar (r := r) (X := L) hf hu e hb).filter_mono
    (hS.punctured.trans nhdsWithin_le_nhds)
  let ew := Slot.price G a.val w.val • Table.eval w
  let ez := Slot.price G b.val z.val • Table.eval z
  have ht : Tendsto (fun t : ℝ => t) ℓ (𝓝[≠] 0) := hS.punctured
  have hh : ∀ᶠ t in ℓ, ew (onChart hf hu r V η a g y (0+t)) =
      1 * ez (onChart hf hu r L η b g y (0+t)) := by
    filter_upwards [hS.eventually,hw,hz] with t ht h₁ h₂
    rw [zero_add] at ht ⊢
    rw [one_mul]
    change Slot.price G a.val w.val * onChart hf hu r V η a g y t w =
      Slot.price G b.val z.val * onChart hf hu r L η b g y t z
    rw [h₁ w,h₂ z]
    exact hS.aligned.transfer (ht.reweight hS.fit c) _ _
      ⟨w.property.1,w.property.2.1⟩ ⟨z.property.1,z.property.2.1⟩ he
  have ht' := Route.Trace.scalar_sample ht ((Arc.expands h₁).map ew)
    ((Arc.expands h₂).map ez) hh j
  rw [one_mul] at ht'
  exact ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
