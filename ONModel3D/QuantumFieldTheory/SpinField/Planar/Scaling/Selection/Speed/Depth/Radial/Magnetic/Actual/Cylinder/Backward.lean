module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Source

/-! Isolate the linear law terms using the degree-zero pair update
and take the limit on every finite panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

open Update.Power (Pair extract)
open Meet.Restart.Layer (average)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {T : Axis.Kernel v}
    {w : Data v D x U}


namespace Data

variable (w : Data v D x U)

def first (j : ℤ) (n i : ℕ) : Reverse.Row A (w.S i) :=
  (Update.Power.update v.interior ((w.prob j).positive i) ((w.next_base j).positive i)
    (w.S i) 0 (w.point j n i)).2

set_option maxHeartbeats 750000 in
theorem row_eq (j : ℤ) (b : Bridge v U (w.base j) (w.next j) ν η) (n : ℕ) :
    ∀ᶠ i in U, w.row n j i = w.first j n i + (w.force j n i).2 := by
  filter_upwards [inside w.time j,w.axis.step n,b.step] with i hi hs hm
  let r := index w.R j i
  let L := Jet.layers w.hκ (w.hq i) (w.Y i) n
  have hq : v.K.push (w.q i r) = w.q i (r+1) := hm.push
  have h₁ (f : Reverse.Test A (w.S i)) :
      w.first j n i f =
        w.F i n (r+1) (Reverse.predict v.interior w.hκ (w.hq i) (w.S i) r f) +
        Interior.charge v.interior w.hκ (w.hq i) (w.S i) L r f := by
    change w.F i n (r+1)
      (Update.posterior v.interior (positive (w.hq i r) w.hκ) (w.S i) 0 (L r) f) +
      Update.average (positive (w.hq i (r+1)) w.hκ) (w.S i)
        (Update.posterior v.interior (positive (w.hq i r) w.hκ) (w.S i) 1 (L r) f) = _
    rw [Update.response_first v.interior _ _ hq,Update.posterior_zero]
    rfl
  apply LinearMap.ext
  intro f
  rw [row,Interior.step v.interior w.hκ (w.hq i) _ L _ f,LinearMap.add_apply,h₁]
  unfold L
  rw [hs _ hi.room,add_right_comm]
  rfl

end Data

namespace Profile

variable (z : Profile w)

theorem backward (j : ℤ) (b : Bridge v U (w.base j) (w.next j) ν η)
    (ht : Station v T) (n r : ℕ) (f : Reverse.Test A r) :
    z.g n j (inject v.fixed r f) =
      ((z.g n (j+1)).comp (operator v T (z.h n j) 0) +
       (average v.fixed).comp (operator v T (z.h n j) 1) + z.forceG T j n) (inject v.fixed r f) := by
  have hh : Realizes U (w.first j n)
      ((z.g n (j+1)).comp (operator v T (z.h n j) 0) +
       (average v.fixed).comp (operator v T (z.h n j) 1)) :=
    ((z.input j n).update b ht w.panel 0).row
  have h := hh.add (z.force_match j b ht n).row
  refine tendsto_nhds_unique (z.law n j r f) ((h r f).congr' ?_)
  filter_upwards [w.row_eq j b n,w.panel.eventually (eventually_ge_atTop r)] with i hi hr
  rw [sample_apply _ hr,sample_apply _ hr,hi]

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
