module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Limit

/-! Fixed finite block reports. The scale, the support and the stochastic
matrix are fixed before any parameters in the candidate table vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter UniqueCFT.Report
open scoped Classical Topology

/-- Relative positions read at a mother cell of scale `b`, and its rule. -/
structure Channel (b : ℕ) (A : Type*) [Fintype A] where
  cell : Finset Site
  rule : (↥cell → A) → Law A

variable {A ι : Type*} {b : ℕ} [Fintype A]

namespace Channel

variable (K : Channel b A)

def input (x : Site → A) (i : Site) (j : ↥K.cell) := x (b • i + j.val)

/-- The lower bound is chosen once, independently of the input law,
the number of cells and the depth of the experiment. -/
theorem positive [Nonempty A] : ∃ κ > (0 : ℝ), ∀ y a, κ ≤ (K.rule y).mass a := by
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ
    (fun y : (↥K.cell → A) × A => (K.rule y.1).mass y.2) Finset.univ_nonempty
  exact ⟨_, (K.rule u.1).positive u.2, fun y a => hu (y, a) (Finset.mem_univ _)⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def sensor : Sensor (Site → A) A where
  read x i := K.rule (K.input x i)
  measurable _ a :=
    (measurable_of_finite (fun y => (K.rule y).mass a)).comp
      (Measurable.of_eval fun _ => measurable_pi_apply _)

def push (q : Letters A) : Letters A := K.sensor.draw q

theorem lower (q : Letters A) {κ : ℝ} (hk : 0 ≤ κ)
    (hk' : ∀ y a, κ ≤ (K.rule y).mass a) :
    Lower (K.push q) κ :=
  K.sensor.lower q hk (fun _ _ a => hk' _ a)

theorem homogeneous {q : Letters A} (h : Homogeneous q) : Homogeneous (K.push q) := by
  refine K.sensor.homogeneous q (fun i => shift (b • i)) (fun i =>
    ⟨measurable_shift _, congrArg ProbabilityMeasure.toMeasure (h _)⟩) ?_
  intro i x j
  change K.rule (K.input x (i + j)) = K.rule (K.input (shift (b • i) x) j)
  apply congrArg
  funext k
  simp only [input, shift, smul_add, add_assoc]

theorem homogeneous_iterate {q : Letters A} (h : Homogeneous q) (n : ℕ) :
    Homogeneous (K.push^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact K.homogeneous ih

/-- One exact probability update, valid even when the input letters
at different sites are correlated. -/
theorem entries_push (q : Letters A) (s : Finset Site) (a : ↥s → A) :
    entries (K.push q) s a =
      ∫ x, ∏ i : ↥s, (K.rule (K.input x i)).mass (a i) ∂q.toMeasure :=
  K.sensor.draw_entries q s a

end Channel

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- An actual stationary probability extending the specified finite table. -/
structure Stationary (K : Channel b A) (p : Table A) (q : Letters A) : Prop where
  table : entries q = p
  shift : Homogeneous q
  fixed : K.push q = q

theorem Stationary.lower {K : Channel b A} {p : Table A} {q : Letters A}
    (h : Stationary K p q) {κ : ℝ} (hk : 0 ≤ κ) (hk' : ∀ y a, κ ≤ (K.rule y).mass a) :
    Lower q κ := by
  simpa only [h.fixed] using K.lower q hk hk'

theorem Stationary.unique {K : Channel b A} {p : Table A} {q r : Letters A}
    (h : Stationary K p q) (h' : Stationary K p r) : q = r :=
  entries_injective (h.table.trans h'.table.symm)

namespace Channel

variable [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] (K : Channel b A)

theorem continuous_push : Continuous K.push := by
  apply closed_entries.isEmbedding.continuous_iff.mpr
  refine continuous_pi fun s => continuous_pi fun a => ?_
  let f : C(Site → A, ℝ) :=
    ⟨fun x => ∏ i : ↥s, (K.rule (K.input x i)).mass (a i),
      continuous_finsetProd _ fun i _ =>
        (continuous_of_discreteTopology (f := fun y => (K.rule y).mass (a i))).comp
          (continuous_pi fun _ => continuous_apply _)⟩
  simp only [Function.comp_apply, entries_push]
  exact ProbabilityMeasure.continuous_integral_continuousMap f

/-- Two sequences of physical readings, before and after one more report,
give the same analytic table in the limit. This proves both probability
and the exact fixed point identity on the whole lattice. -/
theorem stationary_of_limit {l : Filter ι} [l.NeBot] {q : ι → Letters A} {p : Table A}
    (hh : ∀ᶠ n in l, Homogeneous (q n))
    (h : ∀ s a, Tendsto (fun n => entries (q n) s a) l (𝓝 (p s a)))
    (h' : ∀ s a, Tendsto (fun n => entries (K.push (q n)) s a) l (𝓝 (p s a))) :
    ∃ μ : Letters A, Stationary K p μ ∧ Tendsto q l (𝓝 μ) := by
  obtain ⟨μ, he, ht⟩ := of_entry_limit h
  refine ⟨μ, ⟨he, Homogeneous.limit hh ht, entries_injective ?_⟩, ht⟩
  rw [he]
  have hc := ((continuous_entries.comp K.continuous_push).tendsto μ).comp ht
  exact tendsto_nhds_unique hc
    (tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun a => h' s a)

/-- It suffices to identify the limit of each fixed finite reading
of the iterated private experiment. -/
theorem stationary_of_iterate {q : Letters A} {p : Table A} (hh : Homogeneous q)
    (h : ∀ s a, Tendsto (fun n => entries (K.push^[n] q) s a) atTop (𝓝 (p s a))) :
    ∃ μ : Letters A, Stationary K p μ ∧ Tendsto (fun n => K.push^[n] q) atTop (𝓝 μ) := by
  refine K.stationary_of_limit (.of_forall (K.homogeneous_iterate hh)) h ?_
  intro s a
  exact ((h s a).comp (tendsto_add_atTop_nat 1)).congr fun n => by
    simp only [Function.comp_apply, Function.iterate_succ_apply']

end Channel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
