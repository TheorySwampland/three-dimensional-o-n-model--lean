module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! The finite adjoint of an actual channel between its fine and coarse laws. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial

open Filter Finset MeasureTheory Reference
open Meet.Reading
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b r : ℕ} {S V : Finset Site}

theorem integral_average (hq : ∀ W x, 0 < entries q W x) (x : ↥S → A) (f : Hilbert q) :
    (∫ z in event S x, f z ∂q.toMeasure) = entries q S x * (Hilbert.sample q hq).average S x f := by
  rw [(Hilbert.sample q hq).weighted_average]
  exact (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _) f).symm

theorem output {K : Channel (width r) A} (hc : Meet.Mixing.Interior K) (hk : K.push q = p) :
    Tree.Output (Meet.Terminal.rule hc) q.toMeasure p.toMeasure := by
  refine Tree.Output.of_report (Eventually.of_forall fun N v => ?_)
  exact (congrArg (fun z => entries z (box N) v) hk.symm).trans (K.entries_push q (box N) v)

variable [Nonempty A]

theorem column {K : Channel b A} (hq : ∀ W x, 0 < entries q W x) (hk : K.push q = p)
    (hV : K.support S ⊆ V) (v : ↥S → A) (f : Hilbert q) :
    (∫ z in event S v, Reverse.posterior (Hilbert.sample q hq) hk f z ∂p.toMeasure) =
      ∑ w, (∫ x in event V w, f x ∂q.toMeasure) * (K.block S (project hV w)).mass v := by
  let Q := Hilbert.sample q hq
  let P := Hilbert.sample p (Reverse.positive hk)
  rw [integral_average (Reverse.positive hk), Reverse.report Q hk, Reverse.pair S Q hk P]
  simp_rw [integral_average hq]
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := project (A := A) hV)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  rw [Reverse.joint, mul_right_comm, ← Q.marginal hV x f, sum_mul]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

theorem adjoint {K : Channel (width r) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hk : K.push q = p) (f : Hilbert q) :
    Tree.Adjoint (Meet.Terminal.rule hc) q.toMeasure p.toMeasure f
      (Reverse.posterior (Hilbert.sample q hq) hk f) :=
  Eventually.of_forall fun N v => column hq hk (Meet.Terminal.support hc N) v f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial
end
