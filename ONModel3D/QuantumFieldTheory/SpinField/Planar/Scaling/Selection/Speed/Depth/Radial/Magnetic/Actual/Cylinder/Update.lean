module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Bridge
import Mathlib.Tactic.Positivity

/-! Transfer a homogeneous update on the pair of a moving potential
and a signed reading, including the two linear law terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Chain.Scale.Report.Gain.Carrier (Decays canon canon_hasSum layer_size)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open Critical
open scoped RealInnerProductSpace
variable {Q : FieldLaw 2} {Δ : ℝ} (v : Model Q Δ m A)

open Update (Layers)
open Chain.Scale.Report.Gain.Carrier.Contact (expand_add expand_smul)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update.Power (Pair)
variable {v} {Y : I → Layers A} {X : Axis.State v}

open Update.Power (Bound)
variable {p' : I → Letters A} {P P' : ∀ i, Pair A (s i)}

open Letter.Packet (Controlled)
variable {g : Module.Dual ℝ (regular v.fixed)}

open Actual.Update.Ring (Physical Step input input_two input_le)
open Actual.Update.Dual (reading)
open Meet.Restart.Layer (average block)
variable {T : Axis.Kernel v} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}


namespace Input

variable (h : Input v l p p' P X g) (b : Bridge v l p p' ν η) (ht : Station v T)

include h b ht

theorem signed (hs : Tendsto s l atTop) (u : ℕ) :
    Realizes l (fun i => reading v.interior (b.left.positive i) u (P i).1 (P i).2)
      (g.comp (operator v T X u)) := by
  obtain ⟨k,a,hk,hb⟩ := h.bounds
  have hk' : 0 < k := by omega
  obtain ⟨d,hd,C,hC,hu⟩ := hb _ (Update.Ring.input_pos u hk')
  exact read b.left v.interior hs b.physical b.right.positive b.step u hd hC h.field
    (hu.mono fun _ hi => hi.field) h.row hk' hC.le
    (a := a) (hu.mono fun _ hi => hi.row.bound) h.controlled (ht.approximate X u)

theorem probability (hs : Tendsto s l atTop) (u : ℕ) :
    Realizes l (fun i => reading v.interior (b.left.positive i) u (P i).1
      (Update.average (b.right.positive i) (s i)))
      ((average v.fixed).comp (operator v T X u)) := by
  obtain ⟨_,_,_,hb⟩ := h.bounds
  obtain ⟨d,hd,C,hC,hu⟩ := hb _ (Update.Ring.input_pos u (k := 2) zero_lt_two)
  exact read b.left v.interior hs b.physical b.right.positive b.step u hd hC h.field
    (hu.mono fun _ hi => hi.field) (average_follows v.fixed hs b.right) zero_lt_two zero_le_one
    (a := 0) (.of_forall fun i => Update.Power.average_priced (b.right.positive i) (s i) zero_lt_two)
    (Letter.Period.Local.Control.mean v.fixed) (ht.approximate X u)

theorem field_source [l.NeBot] (u : ℕ) :
    Image v l p' (fun i => Update.Field.source v.interior (b.left.positive i) (p' i) u (P i).1)
      (v.U.C v.estimates (vector v T X u)) := by
  obtain ⟨_,_,_,hb⟩ := h.bounds
  obtain ⟨d,hd,C,hC,hu⟩ := hb _ (Update.Ring.input_pos u (k := 2) zero_lt_two)
  obtain ⟨c,hc,B,_,hb'⟩ := Update.Field.result b.physical m u 2 zero_lt_two hd hC
  have hu' : ∀ᶠ i in l, Decays (p' i) 2 c B
      (Update.Field.raw v.interior (b.left.positive i) u (P i).1) := by
    filter_upwards [hu,b.step] with i hi hi'
    exact hb' v.interior (b.left.positive i) (b.right.positive i) hi' hi.field
  exact field_image b.right hc hu' (raw_limit v.interior b.left h.field u) (ht.potential X u)

theorem update [l.NeBot] (hs : Tendsto s l atTop) (u : ℕ) :
    Match v l p' (fun i => Update.Power.update v.interior (b.left.positive i)
      (b.right.positive i) (s i) u (P i)) (v.U.C v.estimates (vector v T X u))
      (g.comp (operator v T X u) + (average v.fixed).comp (operator v T X (u+1))) :=
  ⟨h.field_source b ht u,(h.signed b ht hs u).add (h.probability b ht hs (u+1))⟩

end Input

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
