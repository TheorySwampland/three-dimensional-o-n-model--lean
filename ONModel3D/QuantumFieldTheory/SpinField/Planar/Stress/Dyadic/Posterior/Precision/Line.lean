module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Total

/-! Signal paths through an arbitrary compact prior, including recentering at a true sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision


variable {Ω K : Type} [TopologicalSpace Ω]
    {S : ℝ → K → Ω → ℝ} {V : K → Ω → ℝ}

/-- Motion in amplitude, which remains smooth through zero. -/
structure Line (S : ℝ → K → Ω → ℝ) (V : K → Ω → ℝ) : Prop where
  joint : ∀ i, Continuous fun p : ℝ × Ω => S p.1 i p.2
  velocity : ∀ i, Continuous (V i)
  derivative : ∀ t i ω, HasDerivAt (fun r => S r i ω) (V i ω) t

theorem Line.at_time (h : Line S V) (t : ℝ) (i : K) : Continuous (S t i) :=
  (h.joint i).comp (continuous_const.prodMk continuous_id)

theorem Line.at_state (h : Line S V) (x : Ω) (i : K) : Continuous fun t => S t i x :=
  (h.joint i).comp (continuous_id.prodMk continuous_const)

def relative (W : K → Ω → ℝ) (x : Ω) (i : K) (z : Ω) : ℝ :=
  W i z - W i x

theorem Line.relative (h : Line S V) (x : Ω) :
    Line (fun t => relative (S t) x) (relative V x) where
  joint i := (h.joint i).sub ((h.at_state x i).comp continuous_fst)
  velocity i := (h.velocity i).sub continuous_const
  derivative t i ω := (h.derivative t i ω).fun_sub (h.derivative t i x)

variable [CompactSpace Ω]

theorem Line.bound (h : Line S V) (t : ℝ) :
    ∃ C : K → ℝ, ∀ᶠ r in 𝓝 t, ∀ i x, |S r i x| ≤ C i ∧ |V i x| ≤ C i := by
  have hc := (isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_univ (X := Ω))
  have hm (i : K) : Continuous (fun p : ℝ × Ω => |S p.1 i p.2| + |V i p.2|) :=
    (h.joint i).abs.add ((h.velocity i).comp continuous_snd).abs
  choose C hC using fun i => hc.exists_bound_of_continuousOn (hm i).continuousOn
  refine ⟨C, ?_⟩
  filter_upwards [Icc_mem_nhds (sub_lt_self t one_pos) (lt_add_one t)] with r hr i x
  have hu := hC i (r,x) ⟨hr, Set.mem_univ x⟩
  rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hu
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans hu,
    (le_add_of_nonneg_left (abs_nonneg _)).trans hu⟩

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem window_of_continuous (μ : ProbabilityMeasure Ω) {X : Ω → ℝ} (hx : Continuous X) :
    Window μ X :=
  ⟨hx.measurable, fun d =>
    (hx.abs.pow d).integrable_of_hasCompactSupport (.of_compactSpace _)⟩

theorem Line.family (h : Line S V) (μ : ProbabilityMeasure Ω) (i : K) :
    Family μ (fun t => S t i) := by
  refine ⟨fun t => (h.at_time t i).measurable, fun x => h.at_state x i, fun t => ?_⟩
  obtain ⟨C, hC⟩ := h.bound t
  exact ⟨_, Window.const μ (C i), hC.mono fun _ hr x => (hr i x).1⟩

theorem Line.velocity_family (h : Line S V) (μ : ProbabilityMeasure Ω) (i : K) :
    Family μ (fun _ : ℝ => V i) :=
  Family.fixed (window_of_continuous μ (h.velocity i))

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
