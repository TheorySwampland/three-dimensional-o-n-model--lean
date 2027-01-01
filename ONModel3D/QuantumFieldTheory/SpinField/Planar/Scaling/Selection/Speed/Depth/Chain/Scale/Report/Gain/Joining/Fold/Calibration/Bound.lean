module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.End.Limits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Band

/-! Transfer the common tolerances to the actual letter and sample parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration

open Filter MeasureTheory NonGaussian
open Chain.Scale.Cap.Physical (Limits)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ ε' δ' : ℝ} {M : ℕ}

structure Bound (hν : IsFreeBoundaryState betaChi ν) (ε δ : ℝ) (M : ℕ) : Prop where
  physical : Update.Ring.Physical ν δ
  ring : δ ≤ (Ancestor.Exterior.ring hν).choose
  spatial : δ ≤ (Ancestor.Spatial.supported hν).choose
  screen : δ ≤ (Ancestor.Exterior.wide hν).choose
  decay : ε ≤ (Ancestor.Decay.actual hν).choose
  level : (Ancestor.Decay.actual hν).choose_spec.2.choose ≤ M

theorem physical_lower (h : Update.Ring.Physical ν δ') (hd : δ ≤ δ') :
    Update.Ring.Physical ν δ := by
  intro m d k hk e he D
  obtain ⟨ρ,hρ,h₁⟩ := h m d k hk e he D
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h₁] with s hs A _ _ _ _ q z K hc hq hz H ht hD
  obtain ⟨L,P,O,κ,ε,hε,hP,hO,hp⟩ := ht.reported
  exact hs hc hq hz ⟨ht.homogeneous,ht.push,L,P,O,κ,ε,hε.trans hd,hP,hO,hp⟩ hD

theorem Bound.of_limits (hl : Limits hν ε' δ')
    (hr : δ' ≤ (Ancestor.Exterior.ring hν).choose)
    (hε : ε ≤ δ) (hd : δ ≤ δ')
    (hM : (Ancestor.Decay.actual hν).choose_spec.2.choose ≤ M) :
    Bound hν ε δ M :=
  ⟨physical_lower (Update.Ring.physical hν).choose_spec.2 (hd.trans hl.physical),
    hd.trans hr,hd.trans hl.spatial,hd.trans hl.exterior,hε.trans (hd.trans hl.actual),hM⟩

theorem thresholds (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᶠ δ' in 𝓝[>] (0:ℝ), ∀ {ε' : ℝ}, Limits hν ε' δ' →
      ∀ {ε δ : ℝ}, ε ≤ δ → δ ≤ δ' →
      Bound hν ε δ (Ancestor.Decay.actual hν).choose_spec.2.choose := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (Ancestor.Exterior.ring hν).choose_spec.1)] with δ' hd ε' hl ε δ hε hδ
  exact Bound.of_limits hl hd hε hδ le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
