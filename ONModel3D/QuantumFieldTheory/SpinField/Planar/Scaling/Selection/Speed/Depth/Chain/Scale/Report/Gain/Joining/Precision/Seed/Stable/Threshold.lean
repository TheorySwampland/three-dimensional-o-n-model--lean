module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Traced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Physical

/-! The tolerances of the restart, the physical channel and the
sampling estimates are chosen together before the ternary depth. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {η' ε' : ℝ}


open Chain.Scale.Report.Gain.Carrier.Spin.Run (Comparisons comparisons_of_measured)
open Chain.Scale.Report.Gain.Ladder (tri tri_top)
open Radial.Magnetic.Actual.Bridge (TracedAdmits)

theorem trial_threshold (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hw : Equator.Rigid.Measured ν S p)
    (hε : 0 < ε') (hη : 0 < η') :
    ∃ δ₀ ε₀, ∃ η ∈ Set.Ioc (0:ℝ) η', η ≤ δ₀ ∧
      ∃ ε ∈ Set.Ioc (0:ℝ) ε', ε ≤ η ∧ ε ≤ ε₀ ∧
        (∀ e ≤ ε, TracedAdmits ν e η) ∧
        (∀ᶠ j in atTop, Comparisons hν hS p Q (dimension p Q) (tri j) ε₀ δ₀) ∧
        ∀ᶠ σ in 𝓝[>] (0:ℝ), StableTrial hν hS hp hQ hw ε η σ := by
  obtain ⟨δ₀,hδ,ε₀,he,hcmp⟩ := comparisons_of_measured hν hS hp hw hQ
  obtain ⟨c,hc,ha⟩ := Radial.Magnetic.Actual.Bridge.traced_threshold hν
  let η := min (min η' δ₀) c
  let ε := min (min ε' ε₀) η
  have hη₀ : 0 < η := lt_min (lt_min hη hδ) hc
  have hε₀ : 0 < ε := lt_min (lt_min hε he.1) hη₀
  have hc₀ : η ≤ c := min_le_right _ _
  have he₀ : ε ≤ η := min_le_right _ _
  refine ⟨δ₀,ε₀,η,⟨hη₀,(min_le_left _ _).trans (min_le_left _ _)⟩,
    (min_le_left _ _).trans (min_le_right _ _),ε,
    ⟨hε₀,(min_le_left _ _).trans (min_le_left _ _)⟩,he₀,
    (min_le_left _ _).trans (min_le_right _ _),?_,tri_top.eventually hcmp,
    stable_trial hν hS hp hQ hw hε₀ hη₀⟩
  exact fun _ hb => ha (hb.trans (he₀.trans hc₀)) hc₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
end
