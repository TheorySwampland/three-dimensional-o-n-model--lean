module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Pairing

/-! Read the repriced scalar on the same real arc as the controller. The function is defined on all words, including the empty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

def sample (G : Frame κ) (g : G.Tables) (a₀ : Wide)
    (y : ℝ → Table.Map G.Tone) (t : ℝ) : Table.Map Flow.Family :=
  N.pre (Prod.mk a₀) measurable_prodMk_left
    ((G.read g id measurable_id).map (G.put g a₀.width (y t)))

include e

theorem sample_analytic : AnalyticAt ℝ (sample G g a₀ y) 0 :=
  ((N.pre (Prod.mk a₀) measurable_prodMk_left).analyticAt _).comp
    ((G.read g id measurable_id).analytic.comp_of_eq
      ((Slot.put_analytic g a₀ _).comp e.second) (by rw [e.right,G.put_slice]))

theorem sample_value :
    ∀ᶠ t in 𝓝 (0:ℝ), Scalar G a₀ (sample G g a₀ y t) c (Start.Contact.raw F o a₀ x t) := by
  have ht := e.second.continuousAt.tendsto
  rw [e.right] at ht
  filter_upwards [((Slot.put_limit g a₀).comp ht).eventually
    (G.read g id measurable_id).eval] with t he
  intro w _
  have hy := he a₀ w
  change (G.read g id measurable_id).map (G.put g a₀.width (y t)) (a₀,w) *
    price G true a₀ w = value G.cost G.period_pos (G.put g a₀.width (y t)) a₀.width w at hy
  rw [e.read t] at hy
  have hv : sample G g a₀ y t w = (G.read g id measurable_id).map
      (G.put g a₀.width (y t)) (a₀,w) := N.pre_apply ..
  exact (congrArg (price G true a₀ w * ·) hv).trans ((mul_comm ..).trans hy)

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
