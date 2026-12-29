module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Ward
public import Mathlib.Analysis.Analytic.Constructions

/-! The pointwise limits on overlapping motion neighborhoods agree
because the original angular table and filter stay fixed. This also
gives an analytic extension at a one-sided endpoint of the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic

open Filter MeasureTheory
open Delete.Exterior.Packing renaming Geometry → PackingGeometry
open scoped Topology

variable (E J : Type*) [NormedAddCommGroup E] [MeasurableSpace E] [Fintype J]
    {ι : Type*} (l : Filter ι) (f : ℝ → ι → ℝ)

/-- A local Ward calculation for an actual family of scalar readings.
Only the insertion-free value must be identified with the target. -/
def Around (x : ℝ) : Prop :=
  ∃ (ν : Measure E) (c B A δ R r : ℝ) (M : ℕ)
      (K : Coefficients E J) (G : Slots E J → ℝ → ℝ),
    PackingGeometry ν c B M ∧ 0 < r ∧ r ≤ 1 ∧ 0 ≤ A ∧ 0 ≤ δ ∧ 0 ≤ R ∧
    Ward ν c A δ R r K G ∧
    ∀ t ∈ Metric.ball (0:ℝ) r, Tendsto (f (x+t)) l (𝓝 (G [] t))

variable {E J l f} [BorelSpace E] [SecondCountableTopology E]
    {x : ℝ} {V : Set ℝ}

omit [BorelSpace E] [SecondCountableTopology E] in
theorem Around.limit (h : Around E J l f x) :
    Tendsto (f x) l (𝓝 (limUnder l (f x))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,G,_,hr,_,_,_,_,_,hg⟩ := h
  apply tendsto_nhds_limUnder
  exact ⟨G [] 0,by simpa only [add_zero] using hg 0 (Metric.mem_ball_self hr)⟩

theorem Around.analytic [l.NeBot] (h : Around E J l f x) :
    AnalyticAt ℝ (fun u => limUnder l (f u)) x := by
  obtain ⟨_,_,_,_,_,_,r,_,_,G,hg,hr,hu,hA,hδ,hR,hw,he⟩ := h
  have ha : AnalyticAt ℝ (G []) (x-x) := by
    rw [sub_self]
    exact hw.analytic hg hr hu hA hδ hR
  refine (ha.comp (f := fun u : ℝ => u-x) (analyticAt_id.sub analyticAt_const)).congr ?_
  filter_upwards [Metric.ball_mem_nhds x hr] with u hux
  have ht : u-x ∈ Metric.ball (0:ℝ) r := by
    simpa only [Metric.mem_ball,dist_zero_right,← dist_eq_norm] using hux
  have hh := he (u-x) ht
  rw [add_comm x,sub_add_cancel] at hh
  exact (hh.limUnder_eq).symm

theorem along [l.NeBot] (h : ∀ x ∈ V, Around E J l f x) :
    ∃ a : ℝ → ℝ, AnalyticOnNhd ℝ a V ∧ ∀ x ∈ V, Tendsto (f x) l (𝓝 (a x)) :=
  ⟨fun u => limUnder l (f u),fun _ hx => (h _ hx).analytic,fun _ hx => (h _ hx).limit⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic
end
