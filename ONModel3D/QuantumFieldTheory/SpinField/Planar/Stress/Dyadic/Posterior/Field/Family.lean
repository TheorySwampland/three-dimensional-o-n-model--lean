module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Moment

/-! Local domination for families of magnetic reports over an unbounded prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}

variable {U : Type} [TopologicalSpace U] {F G : U → Ω → ℝ}

/-- A single prior random variable dominates a neighborhood of each
report parameter. Its higher moments allow finite score products. -/
structure Family (ν : ProbabilityMeasure Ω) (F : U → Ω → ℝ) : Prop where
  measurable : ∀ u, Measurable (F u)
  continuous : ∀ ω, Continuous (fun u => F u ω)
  envelope : ∀ u, ∃ A, Window ν A ∧ ∀ᶠ z in 𝓝 u, ∀ ω, |F z ω| ≤ A ω

namespace Family

theorem at_point (hf : Family ν F) (u : U) : Window ν (F u) := by
  obtain ⟨A, ha, he⟩ := hf.envelope u
  exact ha.bound (hf.measurable u) he.self_of_nhds

theorem fixed {X : Ω → ℝ} (hX : Window ν X) : Family ν (fun _ : U => X) :=
  ⟨fun _ => hX.measurable, fun _ => continuous_const,
    fun _ => ⟨_, hX.abs, .of_forall fun _ _ => le_rfl⟩⟩

theorem scalar {g : U → ℝ} (ν : ProbabilityMeasure Ω) (hg : Continuous g) :
    Family ν (fun u _ => g u) := by
  refine ⟨fun _ => measurable_const, fun _ => hg, fun u =>
    ⟨_, Window.const ν (|g u| + 1), ?_⟩⟩
  filter_upwards [hg.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one |g u|))]
    with z hz using fun _ => (show |g z| < |g u| + 1 from hz).le

theorem add (hf : Family ν F) (hg : Family ν G) : Family ν (fun u ω => F u ω + G u ω) := by
  refine ⟨fun u => (hf.measurable u).add (hg.measurable u), fun ω =>
    (hf.continuous ω).add (hg.continuous ω), fun u => ?_⟩
  obtain ⟨A, ha, he⟩ := hf.envelope u
  obtain ⟨B, hb, ht⟩ := hg.envelope u
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [he, ht] with x hx hy ω
  exact (abs_add_le _ _).trans (add_le_add (hx ω) (hy ω))

theorem sub (hf : Family ν F) (hg : Family ν G) : Family ν (fun u ω => F u ω - G u ω) := by
  refine ⟨fun u => (hf.measurable u).sub (hg.measurable u), fun ω =>
    (hf.continuous ω).sub (hg.continuous ω), fun u => ?_⟩
  obtain ⟨A, ha, he⟩ := hf.envelope u
  obtain ⟨B, hb, ht⟩ := hg.envelope u
  refine ⟨_, ha.add hb, ?_⟩
  filter_upwards [he, ht] with x hx hy ω
  exact (abs_sub _ _).trans (add_le_add (hx ω) (hy ω))

theorem mul (hf : Family ν F) (hg : Family ν G) : Family ν (fun u ω => F u ω * G u ω) := by
  refine ⟨fun u => (hf.measurable u).mul (hg.measurable u), fun ω =>
    (hf.continuous ω).mul (hg.continuous ω), fun u => ?_⟩
  obtain ⟨A, ha, he⟩ := hf.envelope u
  obtain ⟨B, hb, ht⟩ := hg.envelope u
  refine ⟨_, ha.mul hb, ?_⟩
  filter_upwards [he, ht] with x hx hy ω
  rw [abs_mul]
  exact mul_le_mul (hx ω) (hy ω) (abs_nonneg _) ((abs_nonneg _).trans (hx ω))

theorem mean [FirstCountableTopology U] (hf : Family ν F) :
    Continuous (fun u => ∫ ω, F u ω ∂ν.toMeasure) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  obtain ⟨A, ha, he⟩ := hf.envelope u
  refine continuousAt_of_dominated (bound := A) (.of_forall fun z =>
    (hf.measurable z).aestronglyMeasurable) ?_ ha.integrable
      (.of_forall fun ω => (hf.continuous ω).continuousAt)
  filter_upwards [he] with z hz
  exact .of_forall fun ω => by rw [Real.norm_eq_abs]; exact hz ω

theorem integrable (hf : Family ν F) (u : U) : Integrable (F u) ν.toMeasure :=
  (hf.at_point u).integrable

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
