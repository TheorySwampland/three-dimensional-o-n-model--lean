module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Sample
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Finite letter probabilities embed the weak law space as a closed subset
of the real tables. In particular, entrywise convergence gives a single
probability on the entire lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter UniqueCFT.Observation
open scoped Classical Topology

variable {A Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

def shift (i : Site) (x : Site → A) (j : Site) := x (i+j)

def Homogeneous (q : Letters A) : Prop := ∀ i, q.map (shift i) = q

theorem measurable_shift (i : Site) : Measurable (shift (A := A) i) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

variable [Fintype A]

section
variable [MeasurableSingletonClass A]

/-- Translation invariance descends through independent reports. The input
action can differ from that on the coarse lattice. -/
theorem Sensor.homogeneous (U : Sensor Ω A) (μ : ProbabilityMeasure Ω) (T : Site → Ω → Ω)
    (ht : ∀ i, MeasurePreserving (T i) μ.toMeasure μ.toMeasure)
    (hr : ∀ i x j, U.read x (i+j) = U.read (T i x) j) : Homogeneous (U.draw μ) := by
  intro i
  have he (x : Ω) : (U.given x).map (shift i) = U.given (T i x) := by
    have h (j : Site) : IsProbabilityMeasure (finiteLaw (U.read x j).mass) :=
      finiteLaw_probability (fun a => ((U.read x j).positive a).le) (U.read x j).total
    unfold given shift
    rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun j => finiteLaw (U.read x j).mass)
      (f := fun j => i+j) (fun _ _ h => add_left_cancel h)]
    simp only [hr]
  apply Subtype.ext
  change (μ.toMeasure.bind U.given).map (shift i) = μ.toMeasure.bind U.given
  rw [Measure.map_bind U.measurable_given.aemeasurable (measurable_shift i).aemeasurable]
  simp_rw [he]
  rw [← Measure.bind_map (ht i).measurable.aemeasurable U.measurable_given.aemeasurable,
    (ht i).map_eq]

theorem entries_injective : Function.Injective (entries (A := A)) := by
  intro q p h
  apply Subtype.ext
  let P (s : Finset Site) := p.toMeasure.map (s.restrict (π := fun _ => A))
  have hp : IsProjectiveLimit (α := fun _ : Site => A) p.toMeasure P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hp
  intro s
  apply Measure.ext_of_singleton
  intro a
  have ha := congrArg (fun f : Table A => ENNReal.ofReal (f s a)) h
  simp only [entries] at ha
  rw [ofReal_measureReal, ofReal_measureReal] at ha
  unfold P
  rw [Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton a),
    Measure.map_apply (Finset.measurable_restrict s) (measurableSet_singleton a)]
  exact ha

end

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

theorem continuous_entries : Continuous (entries (A := A)) := by
  apply continuous_pi
  intro s
  apply continuous_pi
  intro a
  let D := cylinder (α := fun _ : Site => A) s {a}
  have hc : IsClopen D := (isClopen_discrete {a}).preimage (Finset.continuous_restrict s)
  let f : C(Site → A, ℝ) := ⟨D.indicator 1, hc.continuous_indicator continuous_one⟩
  have he (q : Letters A) : entries q s a = ∫ x, f x ∂q.toMeasure :=
    (integral_indicator_one hc.isOpen.measurableSet).symm
  simp_rw [he]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

theorem closed_entries : Topology.IsClosedEmbedding (entries (A := A)) :=
  continuous_entries.isClosedEmbedding entries_injective

/-- No additional compactness or positivity assumptions on the candidate
table, and no simultaneous rate over all finite sets, are needed. -/
theorem of_entry_limit {l : Filter ι} [l.NeBot] {q : ι → Letters A} {p : Table A}
    (h : ∀ s a, Tendsto (fun n => entries (q n) s a) l (𝓝 (p s a))) :
    ∃ μ : Letters A, entries μ = p ∧ Tendsto q l (𝓝 μ) := by
  have ht : Tendsto (entries ∘ q) l (𝓝 p) :=
    tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun a => h s a
  obtain ⟨μ, rfl⟩ := closed_entries.isClosed_range.mem_of_tendsto ht
    (.of_forall fun n => ⟨q n, rfl⟩)
  exact ⟨μ, rfl, closed_entries.tendsto_nhds_iff.mpr ht⟩

theorem Homogeneous.limit {l : Filter ι} [l.NeBot] {q : ι → Letters A} {μ : Letters A}
    (h : ∀ᶠ i in l, Homogeneous (q i)) (ht : Tendsto q l (𝓝 μ)) : Homogeneous μ := by
  intro j
  have hc : Continuous (shift (A := A) j) := continuous_pi fun _ => continuous_apply _
  refine tendsto_nhds_unique ?_ ht
  exact (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous q μ ht hc).congr'
    (h.mono fun i hi => hi j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
