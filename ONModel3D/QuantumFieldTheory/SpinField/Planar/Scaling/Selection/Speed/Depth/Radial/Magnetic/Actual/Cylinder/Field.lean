module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport

/-! Transfer an individual potential after projection. The difference
between raw and centered telescoping sums is a constant. -/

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

open Chain.Scale.Report.Gain.Carrier.Contact (follows_layers decays_limit)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_sum zeroMean_decays)
open Chain.Scale.Report.Gain.Carrier.Transport (summed_hasSum)
open Update.Field (increment increment_sum)
open Meet.Restart.Layer (unitTest)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 650000 in
theorem field_image [l.NeBot] (hp : Base l p v.q)
    {G : Layers A} {z : regular v.fixed} (hd : 0 < d)
    (hY : ∀ᶠ i in l, Decays (p i) 2 d C (Y i))
    (hr : LayersLimit l Y (increment G))
    (ht : Tendsto (fun r => (inject v.fixed r (G r)).val) atTop (𝓝 z.val)) :
    Image v l p (fun i => zeroMean (p i) (Y i)) (v.U.C v.estimates z) := by
  have hb := decays_limit hp.tendsto hp.positive hp.limit zero_lt_two hY hr
  have hs := summed_hasSum hd (k := 1) le_rfl hb
  have he : summed v.q (increment G) = z.val := by
    have hu := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def,increment_sum] at hu
    exact tendsto_nhds_unique hu ht
  obtain ⟨c,hc⟩ := zeroMean_sum hd (k := 1) le_rfl hb
  rw [he] at hc
  let y := z - c • unitTest v.estimates
  have hy : summed v.q (zeroMean v.q (increment G)) = y.val :=
    by
      change _ = z.val - c • (Hilbert.tests v.q).one
      rw [← hc,sub_sub_cancel]
  have hf := hY.mono fun _ hi => zeroMean_decays (k := 2) (by decide) hi
  refine ⟨y,?_,?_,?_⟩
  · unfold y
    rw [map_sub,map_smul,
      v.U.C_unit,smul_zero]
    exact _root_.sub_zero (v.U.C v.estimates z)
  · rw [← hy]
    exact follows_layers hp.tendsto hp.positive hp.limit (k := 1) le_rfl hd hf (center_limit hp hr)
  exact hf.mono fun _ hi => (summed_hasSum hd (k := 1) le_rfl hi).summable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
