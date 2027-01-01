module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Decoder

/-! Use the stationary child decoder on every exterior chart. Each slot reads a product of its own children at the corresponding magnetic coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

open Equator.Rigid (normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior.Ball (values)
open Translation.Placement (Outer Cell Decoder Index tests margin bundle At)
open Selection.Letter.Packet.Field.Radial (System)
open Reading (groupedReader)
variable {A : Type} [Fintype A] {m : ℕ} {Δ : ℝ} {Q : FieldLaw 2}
    {W : Reader A} {a : Decoder Index A}

theorem bundle_word (ha : ∀ ω, a.law (values tests ω) = W.law ω)
    (Δ : ℝ) (m : ℕ) (ω : Field 2) :
    (bundle Δ m a).law (values tests ω) = (groupedReader W Δ m).law ω := by
  unfold groupedReader bundle
  refine congrArg UniqueCFT.Report.Law.array (funext fun e => ?_)
  exact ha ((Selection.Letter.Packet.Sensor.D Δ m ω).comp (Reference.translate e.val))

theorem distant (sy : System Q Δ) (ht : Meet.Restart.Tight W)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω) (m : ℕ)
    (hn : margin n ≤ N+1) (R : Resolution) (d : Spacing) :
    ∃ f : Outer (normalizedLaw Q) (groupedReader W Δ m) n N (zone R n N d),
      ∀ z hz hu, At R n (index R n N z) d origin Δ (f z hz hu) ∧
        (f z hz hu).decoder = bundle Δ m a := by
  have he := bundle_word ha Δ m
  have hx (z : Site) (hz : z ∈ zone R n N d) (hu : z ∉ box N) :=
    ((decode hz hu).2.clear hn).cell sy.normalized (Reading.grouped_tight ht Δ m)
  choose f hf using hx
  refine ⟨fun z hz hu => ⟨_,he,(f z hz hu).image,(f z hz hu).same,(f z hz hu).support⟩,
    fun z hz hu => ⟨?_,rfl⟩⟩
  exact hf z hz hu

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
