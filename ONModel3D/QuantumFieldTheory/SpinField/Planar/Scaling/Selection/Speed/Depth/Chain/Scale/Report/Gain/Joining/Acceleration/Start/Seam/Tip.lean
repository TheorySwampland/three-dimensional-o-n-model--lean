module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Toll

/-! The analytic endpoint transition is a length average of one point mass. The same operator works for every legal position of the distinguished tip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Tip

open Start.Contact (entry End Index Setup output sign)
open Transfer (Map Normal)

variable {d : ℕ} {i : End F} {f : Table.Map Flow.Family} {z : Table.Map (Index d)}

def atom (T : Tuning κ) (i : End F) (c : ℝ) : Map Step Flow.Family :=
  Transfer.pull (cost_pos F T).le (charge T i c) (measurable_charge ..)
    (target T i) (measurable_target ..)

def correction (T : Tuning κ) (i : End F) (c : ℝ) (j : Fin d)
    (z : Table.Map (Index d)) : Operator :=
  (Transfer.lengths Root).comp
    ((times (N.pre (sample j) (measurable_sample j) z)).comp (atom T i c))

theorem correction_normal (T : Tuning κ) (i : End F) (c : ℝ) (j : Fin d)
    (z : Table.Map (Index d)) : Normal (correction T i c j z) :=
  (Transfer.normal_lengths Root).comp
    ((Transfer.normal_times _).comp (Transfer.normal_control _ (measurable_charge ..)
      (measurable_target ..)))

theorem correction_analytic (T : Tuning κ) (i : End F) (c : ℝ) (j : Fin d)
    {z : ℝ → Table.Map (Index d)} (hz : AnalyticAt ℝ z 0) :
    AnalyticAt ℝ (fun t => correction T i c j (z t)) 0 :=
  Transfer.analytic_comp analyticAt_const (Transfer.analytic_times
    (((N.pre (sample j) (measurable_sample j)).analyticAt _).comp hz) analyticAt_const)

theorem correction_eval (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsPoint p.2.2 p.2.1) (i : End F) (hc : 1 ≤ c) (j : Fin d)
    (z : Table.Map (Index d)) (f : Table.Map Flow.Family) :
    correction T i c j z f p =
      ∑' n : ℕ, (1/2)^n * (z (sample j (p,n)) *
        (charge T i c (p,n) * f (target T i (p,n)))) := by
  let Z := N.pre (sample j) (measurable_sample j) z
  refine (Transfer.lengths_eval (times Z (atom T i c f)) p).trans (tsum_congr fun n => ?_)
  have he : Z (p,n) = z (sample j (p,n)) := N.pre_apply ..
  have ht : atom T i c f (p,n) = charge T i c (p,n) * f (target T i (p,n)) :=
    Transfer.pull_exact _ (measurable_charge ..) (measurable_target ..) f _ (charge_bound hs hw hm i hc n)
  change _ * (Z (p,n) * atom T i c f (p,n)) = _
  rw [he,ht]

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
