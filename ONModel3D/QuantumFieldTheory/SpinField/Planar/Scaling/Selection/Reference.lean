module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Visit

/-! Positive stationary references.

Choose the scale and channel by `choose_channel` before forming the
analytic family. On a stationary arc, `Tilt.Calibration.admits` reduces
the two probabilities to scalar layer estimates and a contracting
report graph. Then `Cover.select` (or `select_flat`) gives a common
neighborhood, and `Family.mixed` evaluates the same reference at both
adjacent layers. None of these steps uses a full mesh limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter
open scoped Classical Topology NNReal

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b : ℕ} {K : Channel b A} {U : Reader A}

/-- Initial finite likelihoods, calculated directly on the magnetic field. -/
def Reader.initial (U : Reader A) (μ : FieldLaw 2) : Table A :=
  fun s a => ∫ ω, ∏ i : ↥s, (U.law (ω.comp (translate i))).mass (a i) ∂μ.toMeasure

/-- Exact finite-depth comparison. The right-hand side only involves
the original field integrals and finite stochastic matrices. -/
theorem Reader.depth (U : Reader A) (μ : FieldLaw 2) (K : Channel b A) (n : ℕ) :
    entries (K.push^[n] (U.sensor.draw μ)) = K.advance^[n] (U.initial μ) := by
  induction n with
  | zero => exact funext fun s => funext fun a => U.sensor.draw_entries μ s a
  | succ n ih =>
    rw [Function.iterate_succ_apply', K.entries_advance, ih, Function.iterate_succ_apply']

/-- Supply the pointwise input to `Cover.select`. The graph may be a
closed contraction ball, reached after any finite number of updates.
The only magnetic input at the new parameter consists of finite
polynomial partition estimates and symmetry of the source germ. -/
theorem Tilt.Calibration.admits [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    {Ω : ℕ → Type*} [∀ n, TopologicalSpace (Ω n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, CompactSpace (Ω n)] [∀ n, OpensMeasurableSpace (Ω n)]
    {T : ∀ n, Tilt (Ω n)} {p : Seminorm ℝ (SpinTest 2)} {M : SpinTest 2 → ℝ}
    (L : Tilt.Calibration T p M) (hs : Translation (line M))
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] {F : Y → Y} {c : ℝ≥0}
    (hf : ContractingWith c F) {v : Y} (hv : Function.IsFixedPt F v)
    (P : Y → Table A) (hp : ContinuousAt P v)
    (hstep : ∀ y, K.advance (P y) = P (F y))
    (hstart : ∀ μ, Generates (line M) μ → ∃ k y, K.advance^[k] (U.initial μ) = P y) :
    Admits K U (line M) (P v) := by
  refine ⟨L.trials, hs, Recovers.of_contraction hf hv P hp hstep ?_⟩
  intro μ hg
  obtain ⟨k, y, he⟩ := hstart μ hg
  exact ⟨k, y, (U.depth μ K k).trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
