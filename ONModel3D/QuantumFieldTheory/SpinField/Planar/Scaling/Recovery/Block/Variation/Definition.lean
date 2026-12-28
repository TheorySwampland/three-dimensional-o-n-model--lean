module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Project one coordinate of a density by averaging over a
finite record. The unrevealed coordinate keeps its complete value.
All averages on null cells are assigned zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation

open MeasureTheory Filter
open Compact (Approx Joint)

variable {Ω I J : Type} [m : MeasurableSpace Ω]

def cell (u : Ω → I) (i : I) : Set Ω := {x | u x = i}

def average (μ : Measure Ω) (u : Ω → I) (f : Ω → ℝ) (x : Ω) : ℝ :=
  (∫ a in cell u (u x), f a ∂μ) / μ.real (cell u (u x))

def project (μ : Measure Ω) (u : Ω → I) (K : Ω × Ω → ℝ) (q : Ω × Ω) : ℝ :=
  average μ u (fun a => K (a,q.2)) q.1

def table (μ : Measure Ω) (u : Ω → I) (v : Ω → J) (q : Ω × Ω) : ℝ :=
  μ.real (cell u (u q.1) ∩ cell v (v q.2)) /
    (μ.real (cell u (u q.1)) * μ.real (cell v (v q.2)))

def flag (D : Set Ω) := D.indicator (fun _ => (1:ℝ))

def Predict (μ : Measure Ω) (mA mB : MeasurableSpace Ω) (u : Ω → I) (η : ℝ) : Prop :=
  letI := m
  ∀ D, MeasurableSet[mB] D →
    (∫ x, |(μ[flag D | mA]) x - average μ u (flag D) x| ∂μ) ≤ η

variable [MeasurableSpace I] [MeasurableSingletonClass I] {u : Ω → I}

theorem measurable_cell (hu : Measurable u) (i : I) : MeasurableSet (cell u i) :=
  hu (measurableSet_singleton i)

omit m in
theorem flag_mem (D : Set Ω) (x : Ω) : flag D x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ D <;> simp [flag,hx]

theorem measurable_flag {D : Set Ω} (hd : MeasurableSet D) : Measurable (flag D) :=
  measurable_const.indicator hd

theorem integrable_flag (μ : Measure Ω) [IsFiniteMeasure μ] {D : Set Ω}
    (hd : MeasurableSet D) : Integrable (flag D) μ :=
  (integrable_const _).indicator hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Variation
end
