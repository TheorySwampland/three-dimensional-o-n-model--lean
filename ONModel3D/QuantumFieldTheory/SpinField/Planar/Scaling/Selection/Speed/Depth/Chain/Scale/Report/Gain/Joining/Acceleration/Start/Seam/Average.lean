module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Ball

/-! Integrate only the exterior observation over the opposite region. No other cell is registered along this integration. -/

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

namespace Opposite

open Start.Passage (edge edgeUnit edge_input edge_price edgeMass edge_mass edgeMass_pos edgeCost edgeCost_pos)
open Transfer (Normal Map Place Kernel)
open Start.Contact (Setup)
variable {y : Point 2}

def position (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) :
    Map (Root × Point 2) Place :=
  Transfer.pull (edgeCost_pos F T).le (cost F T b a₀) (measurable_cost ..)
    (location F T b) (measurable_location ..)

def average (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) : Map Root Place :=
  (integral F T b).comp (position F T b a₀)

theorem average_normal (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) :
    Normal (average F T b a₀) :=
  (integral_normal F T b).comp
    (Transfer.normal_control _ (measurable_cost ..) (measurable_location ..))

def opposite (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) (c : ℝ)
    (z : Table.Map Flow.Family) (D : Kernel) : Operator :=
  c • ((times (scalar F b z)).comp ((average F T b a₀).comp D))

theorem normal (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) (c : ℝ)
    (z : Table.Map Flow.Family) {D : Kernel} (h : Normal D) :
    Normal (opposite F T b a₀ c z D) :=
  Transfer.smul_normal ((Transfer.normal_times _).comp ((average_normal F T b a₀).comp h))

theorem analytic (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) (c : ℝ)
    {z : ℝ → Table.Map Flow.Family} {D : ℝ → Kernel}
    (hz : AnalyticAt ℝ z 0) (hD : AnalyticAt ℝ D 0) :
    AnalyticAt ℝ (fun t => opposite F T b a₀ c (z t) (D t)) 0 :=
  (analyticAt_const (v := c)).smul (Transfer.analytic_times
    (((scalar F b).analyticAt _).comp hz) (Transfer.analytic_comp analyticAt_const hD))

theorem average_eval (h : Ample F T K) (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1) (ha : a₀.val ≤ p.1.val) (b : Pair F) (f : Table.Map Place) :
    average F T b a₀ f p = ∫ y : Point 2, density F T b (p,y) *
      (cost F T b a₀ (p,y) * f (location F T b (p,y))) := by
  change (∫ y : Point 2, density F T b (p,y) * position F T b a₀ f (p,y)) = _
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : (p,y) ∈ domain F T b
  · exact congrArg (density F T b (p,y) * ·) (Transfer.pull_exact (edgeCost_pos F T).le
      (measurable_cost F T b a₀) (measurable_location F T b) f (p,y) (bound h hs hw hm hy ha))
  simp only [density,Set.indicator_of_notMem hy,zero_mul]

end Opposite

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
