module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Bound

/-! The terminal update tests both the joined word and the old word. The isolated reading multiplies only the latter. -/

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

def discount (hc : 1 ≤ c) : Map (Place × ℕ) (Place × ℕ) :=
  N.pull id (fun p => (c⁻¹)^p.2) measurable_id
    ((measurable_from_nat (f := fun n : ℕ => (c⁻¹)^n)).comp measurable_snd) zero_le_one
    fun p => by
      have hp := (inv_pos.mpr (one_pos.trans_le hc)).le
      rw [abs_of_nonneg (pow_nonneg hp _)]
      exact pow_le_one₀ hp (inv_le_one_of_one_le₀ hc)

theorem discount_normal (hc : 1 ≤ c) : Normal (discount hc) :=
  normal_pull measurable_id _ zero_le_one _

def before (p : Place × ℕ) := p.1.2.1

theorem measurable_before : Measurable before :=
  (measurable_fst.comp measurable_snd).comp measurable_fst

variable (T : Tuning κ) (K : ℝ) (j : Bool) (i : Fin F.ends.count)

def gain (F : Frame κ) (T : Tuning κ) (K : ℝ) (j : Bool) (i : Fin F.ends.count) :
    Map (Place × ℕ) Flow.Family :=
  pull (capacity_pos F T K).le (basic F j i) (measurable_basic ..)
    (added F i) (measurable_added ..)

def lose (F : Frame κ) (T : Tuning κ) (K : ℝ) (j : Bool) (i : Fin F.ends.count) :
    Map (Place × ℕ) Flow.Family :=
  pull (capacity_pos F T K).le (scalarCost F j i) (measurable_scalarCost ..)
    before measurable_before

def depth (F : Frame κ) (T : Tuning κ) (K : ℝ) (j : Bool) (i : Fin F.ends.count)
    (z : Table.Map Words) : Map (Place × ℕ) Flow.Family :=
  gain F T K j i + (times (N.pre (free F i) (measurable_free ..) z)).comp (lose F T K j i)

theorem depth_normal (z : Table.Map Words) : Normal (depth F T K j i z) :=
  (normal_control _ (measurable_basic ..) (measurable_added ..)).add
    ((normal_times _).comp (normal_control _ (measurable_scalarCost ..) measurable_before))

theorem depth_analytic {z : ℝ → Table.Map Words} (hz : AnalyticAt ℝ z 0) :
    AnalyticAt ℝ (fun t => depth F T K j i (z t)) 0 :=
  analyticAt_const.add (analytic_times
    (((N.pre (free F i) (measurable_free ..)).analyticAt _).comp hz) analyticAt_const)

theorem depth_eval (z : Table.Map Words) (f : Table.Map Flow.Family) (p : Place) (n : ℕ) :
    depth F T K j i z f (p,n) =
      trim (capacity F T K) (basic F j i (p,n)) * f (added F i (p,n)) +
        z (free F i (p,n)) * (trim (capacity F T K) (scalarCost F j i (p,n)) * f p.2.1) := by
  have he : N.pre (free F i) (measurable_free ..) z (p,n) = z (free F i (p,n)) :=
    N.pre_apply ..
  exact congrArg (fun a => gain F T K j i f (p,n) + a * lose F T K j i f (p,n)) he

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
