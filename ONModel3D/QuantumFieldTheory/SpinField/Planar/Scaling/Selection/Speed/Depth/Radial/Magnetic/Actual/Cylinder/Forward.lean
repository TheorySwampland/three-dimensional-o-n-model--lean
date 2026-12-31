module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Shift

/-! The complete projected forward recursion at each positive order. -/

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

open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Spin.Signal (stationary_step)

namespace Profile

variable (z : Profile w)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem forward (j : ℤ) (b : Bridge v U (w.base j) (w.next j) ν η)
    (ht : Station v T) (n : ℕ) :
    z.h n (j+1) = v.U.reduced v.homogeneous v.estimates (z.h n j) + z.forceH T j n := by
  obtain ⟨y,hy,hf,_⟩ := (z.force_match j b ht n).field
  obtain ⟨d,hd,C,hC⟩ := w.next_price n j
  obtain ⟨d',hd',c,hc,B,_,hb⟩ := w.axis.error n 2 le_rfl
  have herr : Tendsto (fun i => Source.factor d' * (B*Real.exp (-(c*w.R i)))) U (𝓝 0) := by
    have ha := (tendsto_natCast_atTop_atTop (R := ℝ)).comp w.time
    simpa only [Function.comp_def,mul_zero] using
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (ha.const_mul_atTop hc)).const_mul B).const_mul
        (Source.factor d')
  have he := arrival v (w.prob j) (w.next_base j) (fun i => w.hh i (index w.R j i))
    hd hC (z.field n j) hf herr
  have ha := (z.next_field n j).eq (w.next_base j).tendsto (he (by
    filter_upwards [hb,b.step,inside w.time j] with i hi hs hi'
    refine ⟨hs.push,source_norm ((w.next_base j).positive i) hd' ?_⟩
    exact hi _ hi'.room hi'.half hs.push))
  have ha' : (z.h n (j+1)).val.val = advance v.homogeneous (model_positive v) v.fixed
      (v.U.I v.fixed (z.h n j)).val + y.val := ha
  rw [stationary_step v.homogeneous (model_positive v) v.estimates (v.U.I v.fixed (z.h n j))] at ha'
  have hreg : v.U.I v.fixed (z.h n (j+1)) =
      Meet.Restart.Layer.advance v.homogeneous v.estimates (v.U.I v.fixed (z.h n j)) + y :=
    Subtype.ext ha'
  have hh := congrArg (v.U.C v.estimates) hreg
  rw [map_add,hy] at hh
  have hret : v.U.C v.estimates (v.U.I v.fixed (z.h n (j+1))) = z.h n (j+1) :=
    DFunLike.congr_fun (v.U.retract v.estimates) (z.h n (j+1))
  rw [hret] at hh
  exact hh

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
