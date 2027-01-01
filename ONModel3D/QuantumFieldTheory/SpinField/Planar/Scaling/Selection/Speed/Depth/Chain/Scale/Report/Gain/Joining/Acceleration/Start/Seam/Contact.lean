module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Right

/-! Retain only the outer source when a template point is touched. The insertion is still charged to the original seam. -/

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

open Start.Contact (Setup)
open Transfer (Reads Scalar Values)

def touched (b : Pair F) (l : Leg F b) (a₀ : Wide) (c : ℝ) (z : Table.Map Flow.Family)
    (D : Operator) :=
  combine F b false a₀ c (scalar F b z) (placed b l D)

theorem touched_law (hs : Setup F T u) (b : Pair F) (l : Leg F b)
    (c : ℝ) (z : Table.Map Flow.Family)
    {D : Operator} (h : Transfer.Shell.Law F u r a₀ D) :
    Law F u r a₀ (touched b l a₀ c z D) :=
  product_law hs (invariant_scalar F b z) (placed_normal b l h.normal)
    (placed_law hs b l h) false c

theorem touched_analytic (b : Pair F) (l : Leg F b) (a₀ : Wide) (c : ℝ)
    {z : ℝ → Table.Map Flow.Family} {D : ℝ → Operator}
    (hz : AnalyticAt ℝ z 0) (hD : AnalyticAt ℝ D 0) :
    AnalyticAt ℝ (fun t => touched b l a₀ c (z t) (D t)) 0 :=
  combine_analytic F b false a₀ c (((scalar F b).analyticAt _).comp hz) (placed_analytic b l hD)

theorem touched_value (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1) (ha : a₀.val ≤ p.1.val) (b : Pair F) (l : Leg F b)
    {D : Operator} {f z : Table.Map Flow.Family} {W : Values} (hz : Scalar F a₀ z c W)
    {V : ℝ} (hD : Slot.price F p.1.val (outer F b p) * D f (location b l p) =
      Transfer.amount c (outer F b p) * V) :
    Slot.price F p.1.val p.2.2 * touched b l a₀ c z D f p =
      Transfer.amount c p.2.2 * (W (inner F b p) * V) := by
  refine combine_exact hs.fit hw hm hs.small ha (scalar_read hs.fit hs.templates hw hm b hz) ?_
  rw [placed_value]
  exact hD

end Tip

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
