module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Step

/-! The auxiliary ball may require shrinking several old magnetic legs. This preliminary edit leaves the charged mark count unchanged. -/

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

def moved (F : Frame κ) (T : Tuning κ) (p : Place) : Place :=
  (p.1,(F.yielded T.finer (node p)).1,p.2.2)

def touched (F : Frame κ) (p : Place) := F.touched (node p)

def clear (F : Frame κ) := {p : Place | touched F p = 0}

def exponent (F : Frame κ) (p : Place) := touched F p - 1

def restore (F : Frame κ) (T : Tuning κ) (p : Place) :=
  (F.finer T.finer).val⁻¹ ^ exponent F p

def weight (F : Frame κ) (T : Tuning κ) (p : Place) :=
  restore F T p * carry F false (moved F T p) / carry F false p

theorem measurable_moved (F : Frame κ) (T : Tuning κ) : Measurable (moved F T) :=
  measurable_fst.prodMk (((F.measurable_yielded _).comp measurable_node).fst.prodMk
    (measurable_snd.comp measurable_snd))

theorem measurable_touched (F : Frame κ) : Measurable (touched F) :=
  F.measurable_touched.comp measurable_node

theorem measurable_clear (F : Frame κ) : MeasurableSet (clear F) :=
  measurable_touched F (measurableSet_singleton 0)

theorem measurable_exponent (F : Frame κ) : Measurable (exponent F) :=
  (measurable_from_nat (f := fun n => n-1)).comp (measurable_touched F)

theorem measurable_restore (F : Frame κ) (T : Tuning κ) : Measurable (restore F T) :=
  (measurable_from_nat (f := fun n : ℕ => (F.finer T.finer).val⁻¹ ^ n)).comp
    (measurable_exponent F)

theorem measurable_weight (F : Frame κ) (T : Tuning κ) : Measurable (weight F T) :=
  ((measurable_restore F T).mul ((measurable_carry ..).comp (measurable_moved F T))).div
    (measurable_carry ..)

theorem moved_marks (F : Frame κ) (T : Tuning κ) (p : Place) :
    count (moved F T p).2.1.2 = count p.2.1.2 := by
  change count (each (Flow.yield F.protect (F.finer T.finer)) p.2.2 p.2.1).2 = _
  rw [edit_all,edit_count]

def change (F : Frame κ) (T : Tuning κ) : Map Place Place :=
  pull (Passage.refinement_pos F T).le (weight F T) (measurable_weight ..) (moved F T)
    (measurable_moved ..)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
