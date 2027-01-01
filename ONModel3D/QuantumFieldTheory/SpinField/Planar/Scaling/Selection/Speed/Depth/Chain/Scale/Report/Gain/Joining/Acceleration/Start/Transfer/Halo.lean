module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Patch

/-! The entire contact shell contribution is a bounded normal operator. The site of the old magnetic point is still available after integrating and summing. -/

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

namespace Shell

open Start.Contact (entry leg Setup)
open scoped ENNReal

def compensation (F : Frame κ) (T : Tuning κ) (c : ℝ) : Map Level Level :=
  pull (Start.Contact.cost_pos F (Start.Contact.width F) (Start.Contact.allowance F T)).le
    (ratio F T c) (ratio_meas ..) id measurable_id

abbrev Operator := Map Root Flow.Family

def halo (F : Frame κ) (T : Tuning κ) (hK : 0 ≤ K) (c : ℝ)
    (g : Table.Map ℕ) (B : Kernel) : Operator :=
  (lengths Root).comp
    ((times (N.pre Prod.snd (measurable_snd : Measurable (Prod.snd : Level → ℕ)) g)).comp
      ((compensation F T c).comp ((patch F T hK).comp B)))

variable (F : Frame κ) (T : Tuning κ) (hK : 0 ≤ K) (c : ℝ)

theorem normal (g : Table.Map ℕ) {B : Kernel} (hB : Normal B) :
    Normal (halo F T hK c g B) :=
  (normal_lengths Root).comp
    ((normal_times _).comp ((normal_control _ (ratio_meas F T c) measurable_id).comp
      ((patch_normal F T hK).comp hB)))

theorem analytic {g : ℝ → Table.Map ℕ} {B : ℝ → Kernel}
    (hg : AnalyticAt ℝ g 0) (hB : AnalyticAt ℝ B 0) :
    AnalyticAt ℝ (fun t => halo F T hK c (g t) (B t)) 0 :=
  analytic_comp analyticAt_const (analytic_times
    (((N.pre Prod.snd (measurable_snd : Measurable (Prod.snd : Level → ℕ))).analyticAt _).comp hg)
      (analytic_comp analyticAt_const (analytic_comp analyticAt_const hB)))

variable {F T c}

theorem eval {p : Root} (hs : Setup F T u) (hc : 1 ≤ c)
    (hw : Carrier F u r X p.2.2) (hm : IsPoint p.2.2 p.2.1) (g : Table.Map ℕ)
    (B : Kernel) (f : Table.Map Flow.Family) :
    halo F T hK c g B f p = ∑' n : ℕ, (1/2)^n *
      (g n * (ratio F T c (p,n) * patch F T hK (B f) (p,n))) := by
  let E := compensation F T c (patch F T hK (B f))
  let L : Table.Map Level := N.pre Prod.snd measurable_snd g
  refine (lengths_eval (times L E) p).trans (tsum_congr fun n => ?_)
  have he : L (p,n) = g n := N.pre_apply Prod.snd measurable_snd g (p,n)
  have ht : E (p,n) = ratio F T c (p,n) * patch F T hK (B f) (p,n) :=
    pull_exact _ (ratio_meas F T c) measurable_id _ _ (ratio_le hs hc hw hm n)
  exact congrArg ((1/2:ℝ)^n * ·) (congrArg₂ (· * ·) he ht)

end Shell

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
