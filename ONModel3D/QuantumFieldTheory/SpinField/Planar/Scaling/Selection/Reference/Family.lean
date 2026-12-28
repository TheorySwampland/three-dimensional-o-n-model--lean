module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Conditional

/-! Simultaneous selection at real stationary points. All auxiliary
experiments use the same computational scale, channel and detector.
The radius is chosen before any finite reading or iteration depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open Filter MeasureTheory Metric
open scoped Topology

variable {A E H J ι : Type*} [Fintype A] [MeasurableSpace A] [TopologicalSpace A]
    [DiscreteTopology A] [BorelSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] {b : ℕ}

/-- A pair of probabilities is selected once at a given parameter and
used for every test at that parameter. Outside the neighborhood the two
functions are arbitrary. -/
structure Family (K : Channel b A) (X : Detector A E) (h : E → H)
    (U : E → Reader A) (G : E → Source) (p : E → Table A) where
  field : E → FieldLaw 2
  letter : E → Letters A
  radius : ℝ
  positive : 0 < radius
  center : h 0 = 0
  κ : ℝ
  lower : 0 < κ
  floor : ∀ y a, κ ≤ (K.rule y).mass a
  realizes : ∀ z, ‖z‖ ≤ radius → h z = 0 →
    Realization K (U z) (G z) (p z) (field z) (letter z)
  detects : ∀ z, ‖z‖ ≤ radius → h z = 0 → X.read (letter z) = X.read (letter 0) + z

variable {K : Channel b A} {X : Detector A E} {h : E → H}
    {U : E → Reader A} {G : E → Source} {p : E → Table A}

/-- The probability construction needs only the source approximation,
source symmetry and convergence of the fixed finite-cylinder updates. -/
def Admits (K : Channel b A) (U : Reader A) (G : Source) (p : Table A) : Prop :=
  Trials G ∧ Translation G ∧ Recovers K U G p

theorem simultaneous [Nonempty A] (h0 : h 0 = 0)
    (hp : ∀ᶠ z in 𝓝 0, h z = 0 → Admits K (U z) (G z) (p z))
    (hx : ∀ᶠ z in 𝓝 0, h z = 0 → X.defect p z = 0) :
    Nonempty (Family K X h U G p) := by
  classical
  obtain ⟨κ, hk, hu⟩ := K.positive
  obtain ⟨r, hr, hf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (hp.and hx)
  have he (z : E) (hz : ‖z‖ ≤ r) :
      (h z = 0 → Admits K (U z) (G z) (p z)) ∧ (h z = 0 → X.defect p z = 0) :=
    hf (show z ∈ closedBall (0:E) r by simpa using hz)
  have hzero : ‖(0:E)‖ ≤ r := by simpa using hr.le
  obtain ⟨ht, hs, ha⟩ := (he 0 hzero).1 h0
  obtain ⟨μ₀, q₀, _⟩ := ha.realization hs ht
  have hex (z : E) : ∃ μ q, ‖z‖ ≤ r → h z = 0 → Realization K (U z) (G z) (p z) μ q := by
    by_cases hgood : ‖z‖ ≤ r ∧ h z = 0
    · obtain ⟨ht', hs', ha'⟩ := (he z hgood.1).1 hgood.2
      obtain ⟨μ, q, hq⟩ := ha'.realization hs' ht'
      exact ⟨μ, q, fun _ _ => hq⟩
    exact ⟨μ₀, q₀, fun hz hz' => (hgood ⟨hz, hz'⟩).elim⟩
  choose μ q hq using hex
  refine ⟨μ, q, r, hr, h0, κ, hk, hu, hq, ?_⟩
  intro z hz hz'
  rw [Detector.read, Detector.read, (hq z hz hz').letter.table, (hq 0 hzero h0).letter.table]
  exact sub_eq_zero.mp ((he z hz).2 hz')

/-- Apply the arc construction to every real zero in a common ball.
For the detecting columns only their Taylor identity along stationary
arcs and analyticity of finitely many entries are used. -/
theorem Cover.select [Fintype ι] [Finite J] [Nonempty A] [CompleteSpace E] [NormedSpace ℝ H]
    (C : Cover J ι h) (h0 : h 0 = 0)
    (hp : ∀ j, ∀ a ∈ C.box j, C.π j a = 0 →
      Along h (C.π j) a (fun z => Admits K (U z) (G z) (p z)))
    (ha : ∀ a, AnalyticAt ℝ (fun z => p z X.sites a) 0)
    (hx : Vanishes h (fun _ : Unit => X.defect p)) :
    Nonempty (Family K X h U G p) := by
  apply simultaneous h0 (C.near_zero hp)
  have hf := C.identity hx ((X.analytic_defect p ha).eventually_analyticAt.mono
    fun _ hz _ => hz)
  exact hf.mono fun _ hz he => hz he ()

/-- On a flat stationary sheet no resolution chart is needed. -/
theorem select_flat [Fintype ι] [Nonempty A] {h : (ι → ℝ) → H}
    {X : Detector A (ι → ℝ)} {U : (ι → ℝ) → Reader A}
    {G : (ι → ℝ) → Source} {p : (ι → ℝ) → Table A}
    (h0 : ∀ᶠ z in 𝓝 0, h z = 0)
    (hp : Along h id 0 (fun z => Admits K (U z) (G z) (p z)))
    (ha : ∀ a, AnalyticAt ℝ (fun z => p z X.sites a) 0)
    (hx : Vanishes h (fun _ : Unit => X.defect p)) :
    Nonempty (Family K X h U G p) := by
  have hf := hx.along ((X.analytic_defect p ha).eventually_analyticAt.mono
    fun _ hz _ => hz) (π := id) (a := 0) analyticAt_id rfl
  exact simultaneous h0.self_of_nhds ((near_zero_of_flat h0 hp).mono fun _ hz _ => hz)
    ((near_zero_of_flat h0 hf).mono fun _ hz _ => hz ())

namespace Family

variable (R : Family K X h U G p)

/-- The same positive lower bound applies to all exterior conditionings
at all the stationary parameters in the chosen ball. -/
theorem lower_at {z : E} (hz : ‖z‖ ≤ R.radius) (he : h z = 0) :
    Lower (R.letter z) R.κ := (R.realizes z hz he).letter.lower R.lower.le R.floor

theorem base : Realization K (U 0) (G 0) (p 0) (R.field 0) (R.letter 0) :=
  R.realizes 0 (by simpa using R.positive.le) R.center

/-- Coincident parameters reached via different boxes or readers must
give the same two probabilities. -/
theorem agree {U' : E → Reader A} (S : Family K X h U' G p) {z : E}
    (hz : ‖z‖ ≤ min R.radius S.radius) (he : h z = 0) :
    R.field z = S.field z ∧ R.letter z = S.letter z :=
  (R.realizes z (le_min_iff.mp hz).1 he).unique (S.realizes z (le_min_iff.mp hz).2 he)

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
