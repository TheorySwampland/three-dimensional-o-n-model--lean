module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Price

/-! The surviving exterior graph keeps its slot price. A scalar interior reading uses its intrinsic diameter, without imposing the fixed cutoff a second time. -/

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

def price (F : Frame κ) : Bool → Wide → Flow.Family → ℝ
  | false => fun a => Slot.price F a.val
  | true => F.diagram.level

theorem price_pos (F : Frame κ) (j : Bool) (a : Wide) (w : Flow.Family) :
    0 < price F j a w := by
  cases j
  · exact Slot.price_pos ..
  exact F.diagram.level_pos ..

theorem measurable_price (F : Frame κ) (j : Bool) :
    Measurable (fun p : Wide × Flow.Family => price F j p.1 p.2) := by
  cases j
  · exact (F.diagram.amp_measurable.comp measurable_snd).mul
      (((Wide.measurable_val.comp measurable_fst).mul
        ((Slot.measurable_size F).comp measurable_snd)).exp)
  exact F.diagram.measurable_level

theorem price_meas {f : P → Wide} {g : P → Flow.Family}
    (F : Frame κ) (j : Bool) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => price F j (f x) (g x)) :=
  (measurable_price F j).comp (hf.prodMk hg)

theorem charge_level (h : Charge F K c v w) (a : Wide) :
    |c| * price F true a v ≤ K * price F true a w :=
  Weight.Pays.level (a := F.diagram.pull (fun _ : Unit => v) measurable_const)
    (c := F.diagram.pull (fun _ : Unit => w) measurable_const)
    (m := fun _ => c) (p := ()) (K := K) h a

theorem pair_level {z : Flow.Family} (h : PairCharge F K c v z w) (a : Wide) :
    |c| * (price F true a v * price F true a z) ≤ K * price F true a w := by
  have ht := Weight.Pays.level (a := (F.diagram.pull (fun _ : Unit => v) measurable_const).mul
      (F.diagram.pull (fun _ : Unit => z) measurable_const))
    (c := F.diagram.pull (fun _ : Unit => w) measurable_const)
    (m := fun _ => c) (p := ()) (K := K) h a
  rw [Weight.mul_level] at ht
  exact ht

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
