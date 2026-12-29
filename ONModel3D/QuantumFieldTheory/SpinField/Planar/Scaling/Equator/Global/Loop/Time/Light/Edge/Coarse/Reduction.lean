module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Definition

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter MeasureTheory UniqueCFT.Entropy
open Equator.Plane (Bit data sample)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology

/-- The actual reduction in the full wave box has the prescribed infinite-plane
limit on every fixed digit window. -/
theorem reduction_limit {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    (l : Filter ℕ) {s : Finset Bit} (x y : Row s) :
    Tendsto (fun p : Index => reduction (data (sample p.2.1)) s (Patch.total p \ s) x y)
      (mesh l) (𝓝 (localState (data ν) s x y)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact (((Equator.Plane.Bridge.entry_limit hν x y).comp (volume_limit l)).eventually_const_lt ha).mono
      fun p hp => hp.trans_le (Equator.Plane.Bridge.discard (sample p.2.1) x y (Patch.total p))
  intro b hb
  obtain ⟨t,ht⟩ := ((tendsto_reduction_apply (data ν) x y).eventually_lt_const hb).exists
  have hlim := (Equator.Plane.Bridge.reduction_limit hν x y (t \ s)).comp (volume_limit l)
  have he := hlim.eventually_lt_const ht
  filter_upwards [he,eventually_total hν l t] with p hp hfit
  exact (reduction_antitone (data (sample p.2.1)) x y (sdiff_le_sdiff_right hfit)).trans_lt hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
