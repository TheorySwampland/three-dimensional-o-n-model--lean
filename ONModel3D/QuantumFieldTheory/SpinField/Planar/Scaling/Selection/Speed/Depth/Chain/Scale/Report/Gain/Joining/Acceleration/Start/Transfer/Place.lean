module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Retain

/-! Coordinates for a local insertion. The active sphere and width remain fixed through an opening. -/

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

abbrev Place := Wide × Flow.Family × Flow.Sphere
abbrev Words := Wide × Flow.Family
abbrev Kernel := Map Place Flow.Family

def carry (F : Frame κ) (j : Bool) (p : Place) := price F j p.1 (pad p.2.1 p.2.2)

theorem measurable_carry (F : Frame κ) (j : Bool) : Measurable (carry F j) :=
  price_meas F j measurable_fst (measurable_pad.comp measurable_snd)

theorem carry_pos (F : Frame κ) (j : Bool) (p : Place) : 0 < carry F j p :=
  price_pos ..

def added (F : Frame κ) (i : Fin F.ends.count) (p : Place × ℕ) :=
  Flow.join p.1.2.1 (shoot F i p.1.2.2 p.2)

def free (F : Frame κ) (i : Fin F.ends.count) (p : Place × ℕ) : Words :=
  (p.1.1,shoot F i p.1.2.2 p.2)

theorem measurable_free (F : Frame κ) (i : Fin F.ends.count) : Measurable (free F i) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_arm F.ratio F.ends.unit (F.ends.inner i)).comp
      (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))

theorem measurable_added (F : Frame κ) (i : Fin F.ends.count) : Measurable (added F i) :=
  measurable_join.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk
    (measurable_free F i).snd)

def basic (F : Frame κ) (j : Bool) (i : Fin F.ends.count) (p : Place × ℕ) :=
  F.swell p.2 * price F j p.1.1 (added F i p) / carry F j p.1

def scalarCost (F : Frame κ) (j : Bool) (i : Fin F.ends.count) (p : Place × ℕ) :=
  -F.swell p.2 * (price F j p.1.1 p.1.2.1 * price F true p.1.1 (free F i p).2) /
    carry F j p.1

theorem measurable_basic (F : Frame κ) (j : Bool) (i : Fin F.ends.count) :
    Measurable (basic F j i) :=
  (F.measurable_swell.mul (price_meas F j (measurable_fst.comp measurable_fst)
    (measurable_added F i))).div ((measurable_carry F j).comp measurable_fst)

theorem measurable_scalarCost (F : Frame κ) (j : Bool) (i : Fin F.ends.count) :
    Measurable (scalarCost F j i) :=
  (F.measurable_swell.neg.mul ((price_meas F j (measurable_fst.comp measurable_fst)
    ((measurable_fst.comp measurable_snd).comp measurable_fst)).mul
      (price_meas F true (measurable_fst.comp measurable_fst)
        (measurable_free F i).snd))).div ((measurable_carry F j).comp measurable_fst)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
