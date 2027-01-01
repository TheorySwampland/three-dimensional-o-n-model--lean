module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Analytic

/-! The complete normalized action at a chosen insertion ball, before integrating its position. -/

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

def action (F : Frame κ) (T : Tuning κ) (K : ℝ) (a₀ : Wide) (hc : 1 ≤ c)
    (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) (L : Table.Map ℕ) : Kernel :=
  let D := opened F T K a₀ hc z d A T.depth false
  select (clear F) (measurable_clear F) D
    ((times (N.pre (exponent F) (measurable_exponent F) L)).comp ((Transfer.change F T).comp D))

variable (F : Frame κ) (T : Tuning κ) (K : ℝ) (a₀ : Wide) (hc : 1 ≤ c)

theorem change_normal : Normal (Transfer.change F T) :=
  normal_control _ (measurable_weight F T) (measurable_moved F T)

theorem action_normal (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) (L : Table.Map ℕ) :
    Normal (action F T K a₀ hc z d A L) := by
  have h := opened_normal F T K a₀ hc z d A T.depth false
  exact select_normal (measurable_clear F) h
    ((normal_times _).comp ((change_normal F T).comp h))

theorem action_analytic {z : ℝ → Table.Map Flow.Family} {d : ℝ → Vector F}
    {A : ℝ → Dual F} {L : ℝ → Table.Map ℕ}
    (hz : AnalyticAt ℝ z 0) (hd : AnalyticAt ℝ d 0)
    (hA : AnalyticAt ℝ A 0) (hL : AnalyticAt ℝ L 0) :
    AnalyticAt ℝ (fun t => action F T K a₀ hc (z t) (d t) (A t) (L t)) 0 := by
  have h := opened_analytic F T K a₀ hc hz hd hA T.depth false
  exact select_analytic (measurable_clear F) h
    (analytic_times (((N.pre (exponent F) (measurable_exponent F)).analyticAt _).comp hL)
      (analytic_comp analyticAt_const h))

theorem action_eval (z : Table.Map Flow.Family) (d : Vector F) (A : Dual F) (L : Table.Map ℕ)
    (f : Table.Map Flow.Family) (p : Place) :
    let D := opened F T K a₀ hc z d A T.depth false
    action F T K a₀ hc z d A L f p =
      if p ∈ clear F then D f p else
        L (exponent F p) * (trim (Passage.refinement F T) (weight F T p) * D f (moved F T p)) := by
  intro D
  refine (select_eval (measurable_clear F) _ _ f p).trans ?_
  split
  · rfl
  exact congrArg (fun a => a * Transfer.change F T (D f) p)
    (N.pre_apply (exponent F) (measurable_exponent F) L p)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
