module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Stack

/-! Read one repriced sample at every available width on a fixed finite chart. The scalar is independent of the unused labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ}
    {η a : Wide} {u c : ℝ}

open Transfer.RealArc (sample sample_analytic sample_value)
open Scaling.Selection.Letter.Period.Magnetic

variable {Z : Type} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c η o g x y)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1) (r : ℝ) (X : Finset Site)

def restrict (I Z : Type) (η a : Wide) :
    Table.Map Flow.Family →L[ℝ] Table.Map (Label.State I Z G u r X) :=
  (N.pre Prod.snd measurable_snd).comp (change hf hu r X η a)

def unmarked (I Z : Type) (η : Wide) (g : G.Tables) (y : ℝ → Table.Map G.Tone)
    (a : Wide) (s : ℝ) : Table.Map (Label.State I Z G u r X) :=
  restrict hf hu r X I Z η a (Transfer.RealArc.sample G g η y s)

include e

theorem unmarked_analytic (I Z : Type) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a, AnalyticAt ℝ (unmarked hf hu r X I Z η g y a) t := by
  filter_upwards [(sample_analytic e).eventually_analyticAt] with t ht a
  exact ((restrict hf hu r X I Z η a).analyticAt _).comp ht

theorem unmarked_value (I Z : Type) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ a : Wide, η.val ≤ a.val → ∀ w : Label.State I Z G u r X,
      Slot.price G a.val w.2.val * unmarked hf hu r X I Z η g y a s w =
        Transfer.amount c w.2.val * Acceleration.Start.Contact.raw F o η x s w.2.val := by
  filter_upwards [sample_value e] with s hs a ha w
  have he : unmarked hf hu r X I Z η g y a s w =
      change hf hu r X η a (Transfer.RealArc.sample G g η y s) w.2 :=
    N.pre_apply Prod.snd measurable_snd _ w
  exact (congrArg (Slot.price G a.val w.2.val * ·) he).trans
    ((change_value hf hu ha _ w.2).trans (hs _ ⟨w.2.property.1,w.2.property.2.1⟩))

theorem unmarked_vacuum (I : Type) (z : Z) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ a : Wide, η.val ≤ a.val →
      Real.exp a.val * unmarked hf hu r X I Z η g y a s (Route.Body.initial I z G u r X) = 1 := by
  have hc : count Placement.empty.2 = 0 := sum_eq_zero fun i _ => Fin.elim0 i
  filter_upwards [unmarked_value e hf hu r X I Z] with s hs a ha
  rw [← Placement.price_empty G a.val]
  refine (hs a ha (Route.Body.initial I z G u r X)).trans ?_
  change Transfer.amount c Placement.empty *
    Acceleration.Start.Contact.raw F o η x s Placement.empty = 1
  rw [Transfer.amount,hc,pow_zero,one_mul,Acceleration.Start.Contact.raw,Flow.value,ite_eq_left (show Placement.empty.1 = 0 from rfl)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
