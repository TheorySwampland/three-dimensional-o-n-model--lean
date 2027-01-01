module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build

/-! The analytic tables used by the local insertion come directly from the same solved response. This includes the geometric correction on the refined points. -/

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

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

def sampled {P : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (S : F.Quantity o P) (a₀ : Wide) (x : ℝ → Table.Map F.Tone) (t : ℝ) :=
  S.sampled a₀ (F.put o a₀.width (x t))

include e in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem sampled_analytic {P : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (S : F.Quantity o P) : AnalyticAt ℝ (sampled S a₀ x) 0 :=
  (S.analytic_sampled a₀).comp_of_eq ((Slot.put_analytic o a₀ _).comp e.first)
    (by rw [e.left,F.put_slice])

include e in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem sampled_form {P : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (S : F.Quantity o P) (hS : S.weight = Weight.one) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, sampled S a₀ x t i = S.form (Start.Contact.raw F o a₀ x t) i := by
  have ht := e.first.continuousAt.tendsto
  rw [e.left] at ht
  exact ht.eventually (Slot.sampled_entry a₀ S hS)

def shrink := F.climb s.steady T.finer s.fine s.fine'

def shell : F.Quantity o ℕ :=
  s.motor.zeroth.times (s.motor.soft.pull (fun _ => ()) measurable_const)
    s.motor.zeroth_weight (Symbol.pull_one s.motor.soft_weight _ _)

def dual := F.clamp s.twin rfl

def atoms := F.charge s.column rfl

theorem shell_form (V : Values) (n : ℕ) :
    (shell s).form V n = s.motor.zeroth.form V n * s.motor.soft.form V () := rfl

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
