module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Magnetic
public import Mathlib.Topology.MetricSpace.Contracting

/-! Recovery of the analytic letter table by actual private sampling.
Only the graph update is required to contract. The transfer on full
probability laws is not assumed contractive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter
open scoped Topology NNReal Classical

variable {A : Type*} [Fintype A] {b : ℕ} {K : Channel b A}
    {U : Reader A} {G : Source} {p : Table A} {μ : FieldLaw 2}

/-- Signed finite-table update, defined before proving positivity. -/
def Channel.advance (K : Channel b A) (p : Table A) : Table A :=
  fun s a => ∑ y, p (K.support s) y * (K.block s y).mass a

/-- A positive approximation to the real source on one seminorm ball. -/
def Trials (G : Source) : Prop :=
  ∃ (u : ℕ → FieldLaw 2) (r : Seminorm ℝ (SpinTest 2)) (B : ℝ),
    Continuous r ∧ (∀ n, Bounded r B (u n)) ∧ Approaches u G

theorem Trials.realize (h : Trials G) : ∃! μ, Generates G μ := by
  obtain ⟨_, _, _, hr, hb, hg⟩ := h
  obtain ⟨μ, hm, _⟩ := hg.realize hr hb
  exact ⟨μ, hm, fun _ h' => h'.unique hm⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Channel.entries_advance (K : Channel b A) (q : Letters A) :
    entries (K.push q) = K.advance (entries q) :=
  funext fun s => funext fun a => K.update q s a

/-- Recovery is only an entrywise assertion at a fixed source.
The limit table need not be a probability in the definition. -/
def Recovers (K : Channel b A) (U : Reader A) (G : Source) (p : Table A) : Prop :=
  ∀ μ, Generates G μ → ∀ s a,
    Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) s a) atTop (𝓝 (p s a))

/-- After a finite number of steps the initial sensor enters the
contracting graph. A continuous reading at the fixed point and the
finite update identity suffice to identify every cylinder. -/
theorem Recovers.of_contraction {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {F : Y → Y} {c : ℝ≥0} (hf : ContractingWith c F) {v : Y} (hv : Function.IsFixedPt F v)
    (T : Y → Table A) (ht : ContinuousAt T v)
    (hstep : ∀ y, K.advance (T y) = T (F y))
    (hstart : ∀ μ, Generates G μ → ∃ n y, entries (K.push^[n] (U.sensor.draw μ)) = T y) :
    Recovers K U G (T v) := by
  have : Nonempty Y := ⟨v⟩
  intro μ hg s a
  obtain ⟨m, y, hy⟩ := hstart μ hg
  have he (n : ℕ) : entries (K.push^[n+m] (U.sensor.draw μ)) = T (F^[n] y) := by
    rw [Function.iterate_add_apply]
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [Function.iterate_succ_apply', K.entries_advance, ih, hstep,
        Function.iterate_succ_apply']
  have hl : Tendsto (fun n => F^[n] y) atTop (𝓝 v) := by
    rw [hf.fixedPoint_unique hv]
    exact hf.tendsto_iterate_fixedPoint y
  apply (tendsto_add_atTop_iff_nat m).mp
  have hh := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (ht.tendsto.comp hl) s) a
  exact hh.congr fun n => by simp only [he, Function.comp_apply]

variable [TopologicalSpace A] [OpensMeasurableSpace (Site → A)]

/-- Both actual probabilities refer to the same magnetic table. -/
structure Realization (K : Channel b A) (U : Reader A) (G : Source) (p : Table A)
    (μ : FieldLaw 2) (q : Letters A) : Prop where
  magnetic : Generates G μ
  letter : Stationary K p q
  sample : Tendsto (fun n => K.push^[n] (U.sensor.draw μ)) atTop (𝓝 q)

theorem Realization.unique {U' : Reader A} {ν : FieldLaw 2} {q r : Letters A}
    (h : Realization K U G p μ q) (h' : Realization K U' G p ν r) :
    μ = ν ∧ q = r := ⟨h.magnetic.unique h'.magnetic, h.letter.unique h'.letter⟩

theorem Recovers.realization [DiscreteTopology A] [BorelSpace A]
    (h : Recovers K U G p) (ht : Translation G) (hp : Trials G) :
    ∃ μ q, Realization K U G p μ q := by
  obtain ⟨μ, hm, _⟩ := hp.realize
  obtain ⟨q, hq, hl⟩ := K.stationary_of_iterate (U.homogeneous hm ht) (h μ hm)
  exact ⟨μ, q, hm, hq, hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
