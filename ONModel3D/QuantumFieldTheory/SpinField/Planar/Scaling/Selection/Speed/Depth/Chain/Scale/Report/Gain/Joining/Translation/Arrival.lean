module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Limit

/-! The limiting homogeneous law reads the same translated cylinders as each microscopic prediction trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open UniqueCFT.Observation
open Finset hiding expect
open Recovery.Letter (Word)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ι : Type*} {l : Filter ι} {W : Series A} {t : ℝ}

def LocalSeries (l : Filter ι) (p : ι → Letters A) (W : Series A) (t : ℝ) : Prop :=
  ∀ {V : Finset Site} {f : Test A}, Reads V f → ∃ z : ℝ,
    Tendsto (fun i => expect (p i) f) l (𝓝 z) ∧ HasSum (fun k => W k f*t^k) z

def event (S : Finset Site) (x : ↥S → A) : Test A :=
  (cylinder (α := fun _ : Site => A) S {x}).indicator (fun _ => (1:ℝ))

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem event_reads (S : Finset Site) (x : ↥S → A) : Reads S (event S x) :=
  Translation.test S x

omit [Fintype A] [Nonempty A] in
theorem event_mean (μ : Letters A) (S : Finset Site) (x : ↥S → A) :
    expect μ (event S x) = entries μ S x := by
  have hm : MeasurableSet (cylinder (α := fun _ : Site => A) S {x}) :=
    (measurable_restrict S) (measurableSet_singleton _)
  unfold expect event
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  rfl

theorem LocalSeries.limit [l.NeBot] {p : ι → Letters A} (h : LocalSeries l p W t) :
    ∃ μ : Letters A, Represents W μ t ∧ ∀ {V : Finset Site} {f : Test A}, Reads V f →
      Tendsto (fun i => expect (p i) f) l (𝓝 (expect μ f)) := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  let w : Reference.Table A := fun S x => (h (event_reads S x)).choose
  have hw : ∀ S x, Tendsto (fun i => entries (p i) S x) l (𝓝 (w S x)) := by
    intro S x
    simpa only [event_mean,w] using (h (event_reads S x)).choose_spec.1
  obtain ⟨μ,_,hp⟩ := of_entry_limit hw
  have hl : ∀ {V : Finset Site} {f : Test A}, Reads V f →
      Tendsto (fun i => expect (p i) f) l (𝓝 (expect μ f)) :=
    fun {_ _} hf => (Joining.expect_continuous hf).continuousAt.tendsto.comp hp
  refine ⟨μ,?_,hl⟩
  intro V f hf
  obtain ⟨z,hz,hz'⟩ := h hf
  exact (tendsto_nhds_unique hz (hl hf)) ▸ hz'

namespace Experiment

variable {Ω : Type} [MeasurableSpace Ω] (e : Seed.Experiment A Ω)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem measurable : Measurable e.report := by
  refine Measurable.of_eval fun v => ?_
  have hz : 0 ∈ box 0 := Critical.mem_box_norm.mpr (by simp)
  let i : ↥(box 0) := ⟨0,hz⟩
  have he : (fun ω => e.report ω v) = fun ω => Seed.read e.report v 0 ω i := by
    funext ω
    change e.report ω v = e.report ω (v+0)
    rw [add_zero]
  rw [he]
  exact fun s _ => (e.shown v 0).known {w | w i ∈ s}

def reports : Letters A := e.μ.map e.report

theorem table (v : Site) (r : ℕ) (x : Word A r) :
    e.law v r x = expect (reports e) (event (box r) x ∘ Reference.shift v) := by
  have hf := (event_reads (box r) x).shift v
  rw [expect,reports,ProbabilityMeasure.toMeasure_map,
    integral_map (measurable e).aemeasurable (Carrier.Spin.word_measurable hf.support).aestronglyMeasurable]
  have h := (e.shown v r).law (fun y => if y = x then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [event,Set.indicator,mem_cylinder,Set.mem_singleton_iff,Function.comp_apply,Seed.read]
  exact if_congr Iff.rfl rfl rfl

end Experiment

theorem arrives [l.NeBot] {Ω : ι → Type} [∀ i, MeasurableSpace (Ω i)]
    (e : ∀ i, Seed.Experiment A (Ω i)) {X : ℕ → Removal A}
    (ha : LocalSeries l (fun i => Experiment.reports (e i)) W t)
    (h : Fast X W) (hs : Smooth X) (hb : Bounded W) :
    ∃ μ : Letters A, Represents W μ t ∧ Homogeneous μ ∧ Seed.Arrives l (fun i => (e i).law) μ := by
  obtain ⟨μ,hr,hl⟩ := ha.limit
  have hm := homogeneous h hs hb hr
  refine ⟨μ,hr,hm,fun v r x => ?_⟩
  have hf := event_reads (box r) x
  have hv := hl (hf.shift v)
  rw [hf.expect_shift hm,event_mean] at hv
  simp_rw [Experiment.table]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
