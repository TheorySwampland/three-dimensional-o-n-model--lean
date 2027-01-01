module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Place

/-! Two representations of a blocked insertion. The exterior graph is retained in either case. The scalar piece is always evaluated at the original narrow width. -/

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

abbrev Pair (F : Frame κ) := Fin F.ends.count × Fin F.ends.count

def node (p : Place) := tag p.2

theorem measurable_node : Measurable node :=
  (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_const)

def blocked (F : Frame κ) : Set Place := node ⁻¹' F.blocked

def inside (F : Frame κ) : Set Place := node ⁻¹' F.interior

theorem blocked_meas (F : Frame κ) : MeasurableSet (blocked F) :=
  measurable_node F.measurableSet_blocked

theorem inside_meas (F : Frame κ) : MeasurableSet (inside F) :=
  measurable_node F.measurableSet_interior

def dropped (F : Frame κ) (p : Place) : Place := (p.1,(F.dropped (node p)).1,p.2.2)

def inner (F : Frame κ) (b : Pair F) (p : Place) := F.closed b.1 true (node p)

def outer (F : Frame κ) (b : Pair F) (p : Place) := F.closed b.2 false (node p)

def nextIn (F : Frame κ) (a₀ : Wide) (b : Pair F) (p : Place) : Place :=
  (a₀,inner F b p,p.2.2)

def nextOut (F : Frame κ) (b : Pair F) (p : Place) : Place := (p.1,outer F b p,p.2.2)

theorem measurable_dropped (F : Frame κ) : Measurable (dropped F) :=
  measurable_fst.prodMk ((F.measurable_dropped.comp measurable_node).fst.prodMk
    (measurable_snd.comp measurable_snd))

theorem measurable_inner (F : Frame κ) (b : Pair F) : Measurable (inner F b) :=
  (F.measurable_closed _ _).comp measurable_node

theorem measurable_outer (F : Frame κ) (b : Pair F) : Measurable (outer F b) :=
  (F.measurable_closed _ _).comp measurable_node

theorem measurable_nextIn (F : Frame κ) (a₀ : Wide) (b : Pair F) :
    Measurable (nextIn F a₀ b) :=
  measurable_const.prodMk ((measurable_inner ..).prodMk (measurable_snd.comp measurable_snd))

theorem measurable_nextOut (F : Frame κ) (b : Pair F) : Measurable (nextOut F b) :=
  measurable_fst.prodMk ((measurable_outer ..).prodMk (measurable_snd.comp measurable_snd))

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
