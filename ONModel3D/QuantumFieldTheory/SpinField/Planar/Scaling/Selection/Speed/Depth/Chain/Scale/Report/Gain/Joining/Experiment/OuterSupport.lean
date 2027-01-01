module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Locations

/-! Every exterior decoder is measurable using only magnetic tests separated from the central tiles by half a cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Equator.Rigid (normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation.Placement (Outer Index probe probe_support tests install external)
open Spherical.Atlas (Resolution)
open scoped Classical Topology

namespace Exchange

variable {A : Type} [Fintype A] {m k N : ℕ} {Q : FieldLaw 2}
    {Y : Reader (Word A m)} {Z : Finset Site} {z : Site}
    {s : Resolution} {d : Spacing} {Δ : ℝ} {I : Site → Fin (s.count k)}
    {v : Translation.Placement.Outer (normalizedLaw Q) Y k N Z}
    (h : Locations s d Δ I v) (hz : z ∈ Z) (hu : z ∉ box N)

include h in
theorem Locations.support (u : Index) :
    tsupport ⇑((v z hz hu).image u) ⊆ {x | (N:ℝ)+1/2 < ‖x‖} := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := (h.cap z hz hu).2.2 u hx
  exact lt_of_lt_of_le (add_lt_add_right (by norm_num : (1:ℝ)/2 < 1) _)
    ((h.far z hz hu).bound (s.site_cap k (I z) probe (probe_support u hp)))

include h hz hu in
theorem Locations.measurable (a : Word A m) :
    Measurable[information {x | (N:ℝ)+1/2 < ‖x‖}]
      (fun ω => ((install v).read ω z).mass a) := by
  let : MeasurableSpace (Field 2) := information {x | (N:ℝ)+1/2 < ‖x‖}
  have hm : Measurable (values (v z hz hu).image) :=
    Measurable.of_eval fun u => supported (h.support hz hu u)
  simp only [external v hz hu]
  exact ((v z hz hu).decoder.measurable a).comp hm

end Exchange
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
