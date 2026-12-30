module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Estimate

/-! The detector estimates supply simultaneous moment bounds on the
actual reports, with a comparison-specific spatial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Reference Meet
open Chain.Scale.Report (Track gap strong)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b m : ℕ} {K : Channel b A} {u : Letters A}
    {l : Filter ℕ} {w : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p z : ℕ → ℤ → Letters A}

/-- The two tracks and the local bounds used to recover their strong
distances from the central detector reading. -/
structure Linked (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (K : Channel b A) (u : Letters A)
    (κ : ℝ) (D : Detector A X) (p z : ℕ → ℤ → Letters A) : Prop where
  target : Track l w K u p κ
  source : Track l w K u z κ
  lower : 0 < κ
  floor : Lower u κ
  speed : PositiveScale l w
  depth : 0 < m
  start : ∃ τ > (0 : ℝ), Chain.Scale.Report.Gain.Initial l w m p z τ
  improve : Chain.Scale.Report.Gain.Improve l w m D p z

def size (D : Detector A X) (p z : ℕ → ℤ → Letters A) (w : ℕ → ℝ) (m : ℕ) :=
  scale (fun s => gap D p z s 0) w m

theorem Linked.moments (h : Linked l w m K u κ D p z) :
    ∃ d : ℕ → ℕ, ∀ k : ℕ, 2 ≤ k → ∀ L > (0 : ℝ),
      Meet.Envelope l (fun n => L * window (size D p z w m) n) (size D p z w m)
        (strong k (d k) p z) := by
  obtain ⟨τ,hτ,h₀⟩ := h.start
  exact h.improve.envelope h.target h.source (Reading.positive h.floor h.lower)
    h.speed h.depth hτ h₀

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {c : Letter.Pattern A → ℝ}

theorem Linked.reports (h : Linked l w m K u κ D p z)
    (Z₀ : ∀ s i, Reading.Sample B (z s i)) :
    ∃ d : ℕ → ℕ, Clipping.Reports l (size D p z w m)
      (Reading.reports Reading.cubes Z₀ p) (Chain.Scale.Report.weight d) := by
  obtain ⟨d,hd⟩ := h.moments
  exact ⟨d,Chain.Scale.Report.reports d Z₀ hd⟩

theorem Linked.control (h : Linked l w m K u κ D p z)
    (Z₀ : ∀ s i, Reading.Sample B (z s i)) (hc : ∀ x, 0 < c x) (hcost : Priced c) :
    ObservedTable.Control l (size D p z w m) Z₀ Reading.cubes p c := by
  obtain ⟨_,hr⟩ := h.reports Z₀
  exact hcost.control hc hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
end
