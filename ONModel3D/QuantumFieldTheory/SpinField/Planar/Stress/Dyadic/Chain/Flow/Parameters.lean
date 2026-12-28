module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Gain

/-!
# The report under a common motion and two individual motions

The individual parameter is the outer derivative. The common parameter
is the inner derivative, and only this parameter uses the comparison of
magnetic moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {I : Type} [Fintype I] {L : ℝ}

def pair (ν : ProbabilityMeasure Ω) (S V U A : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) : ℝ :=
  secondValue (posterior ν S y) (totalScore S V y) (totalScore S U y) (rateValue S V U A y)

structure Row (I : Type) (ν : ProbabilityMeasure Ω) where
  sensors : I × Fin 2 → Curve ν
  common : I × Fin 2 → Curve ν
  move : ℝ → I × Fin 2 → Curve ν
  base : ∀ x, table (move x) 0 = table sensors x
  speed : ∀ x, slope (move x) 0 = table common x

namespace Row

variable (P : Row I ν) (y : I × Fin 2 → ℝ)

structure Valid (L : ℝ) : Prop where
  sensors : Primed P.sensors L
  velocity : Primed P.common L
  common : ∀ x ∈ Set.Icc (0 : ℝ) 1, Primed (P.move x) L
  comparison : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Report.Comparison ν (table (P.move x) t) (table (P.move x) 0) L

def log (x t : ℝ) : ℝ := Real.log (marginal ν (table (P.move x) t) y)

def first : ℝ → ℝ := average P.sensors y (drive P.sensors P.common y).toPath

def result : ℝ := pair ν (table P.sensors 0) (table P.common 0)
    (slope P.sensors 0) (slope P.common 0) y

theorem first_eq (x : ℝ) :
    P.first y x = average (P.move x) y (scorePath (P.move x) y) 0 := by
  rw [first, average, average, drive_val, score_val, P.base, P.speed]

variable {P y}

theorem Valid.ball (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, Ball ν (table P.sensors x) y L := by
  intro x hx
  rw [← P.base]
  exact of_comparison (h.comparison x hx 0 ⟨le_rfl, zero_le_one⟩) hy

theorem Valid.inner (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, Report.Step (P.log y x) (P.first y x) (Real.exp (L ^ 5)) := by
  intro x hx
  rw [P.first_eq]
  exact ((h.common x hx).regular (fun t ht => of_comparison (h.comparison x hx t ht) hy)).log_step
    (h.ball hy x hx).large

theorem Valid.outer (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    Report.Step (P.first y) (P.result y) (Real.exp (L ^ 5)) := by
  have he := h.sensors.pair h.velocity (h.ball hy)
  rw [drive_val, score_val, drive_rate] at he
  exact he

theorem Valid.estimate (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    |P.result y| ≤ Real.exp (-(L ^ 6)) :=
  Report.log_pair (S := fun x t => table (P.move x) t) hy h.comparison
    (h.inner hy) (h.outer hy)

end Row

def triple (ν : ProbabilityMeasure Ω) (S V U A T B : I × Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ) : ℝ :=
  thirdValue (posterior ν S y) (totalScore S V y) (totalScore S U y) (totalScore S T y)
    (rateValue S V U A y) (rateValue S V T B y)

structure Column (I : Type) (ν : ProbabilityMeasure Ω) where
  inner : ℝ → Row I ν
  sensors : I × Fin 2 → Curve ν
  common : I × Fin 2 → Curve ν
  row : I × Fin 2 → Curve ν
  cross : I × Fin 2 → Curve ν
  base : ∀ t, table (inner t).sensors 0 = table sensors t
  all : ∀ t, table (inner t).common 0 = table common t
  speed : ∀ t, slope (inner t).sensors 0 = table row t
  mixed : ∀ t, slope (inner t).common 0 = table cross t

namespace Column

variable (P : Column I ν) (y : I × Fin 2 → ℝ)

structure Valid (L : ℝ) : Prop where
  inner : ∀ x ∈ Set.Icc (0 : ℝ) 1, (P.inner x).Valid L
  sensors : Primed P.sensors L
  common : Primed P.common L
  row : Primed P.row L
  cross : Primed P.cross L
  independent : ∀ i, (Frozen (P.row i) ∧ Frozen (P.cross i)) ∧
    ((∀ t, (P.row i).val t = 0 ∧ (P.cross i).val t = 0) ∨
      (Frozen (P.sensors i) ∧ Frozen (P.common i)))

def second : ℝ → ℝ :=
  reaction P.sensors y (drive P.sensors P.common y) (drive P.sensors P.row y)
    (rate P.sensors P.common P.row P.cross y)

def result : ℝ :=
  triple ν (table P.sensors 0) (table P.common 0) (table P.row 0) (table P.cross 0)
    (slope P.sensors 0) (slope P.common 0) y

theorem second_eq (t : ℝ) : P.second y t = (P.inner t).result y := by
  rw [second, reaction_value, drive_val, drive_val, rate_val, Row.result,
    P.base, P.all, P.speed, P.mixed]
  rfl

variable {P y}

theorem Valid.frozen_score (h : P.Valid L) (y : I × Fin 2 → ℝ) :
    Frozen (drive P.sensors P.row y) := by
  intro t
  ext ω
  rw [drive_val, drive_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨hu, _⟩, hi⟩ := h.independent i
  rcases hi with he | ⟨hs, _⟩
  · simp [table, (he t).1, (he 0).1]
  simp only [table, hs t, hu t]

theorem Valid.frozen_rate (h : P.Valid L) (y : I × Fin 2 → ℝ) :
    Frozen (rate P.sensors P.common P.row P.cross y) := by
  intro t
  ext ω
  rw [rate_val, rate_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨hu, ha⟩, hi⟩ := h.independent i
  rcases hi with he | ⟨hs, hv⟩
  · simp [table, (he t).1, (he 0).1, (he t).2, (he 0).2]
  simp only [table, hs t, hv t, hu t, ha t]

theorem Valid.outer (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    Report.Step (P.second y) (P.result y) (Real.exp (L ^ 5)) := by
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, Ball ν (table P.sensors t) y L := by
    intro t ht
    rw [← P.base]
    exact (h.inner t ht).ball hy 0 ⟨le_rfl, zero_le_one⟩
  have he := h.sensors.triple h.common h.row h.cross hb (h.frozen_score y) (h.frozen_rate y)
  rw [drive_val, drive_val, score_val, rate_val, drive_rate] at he
  exact he

theorem Valid.estimate (h : P.Valid L) (hy : ∑ i, (y i)^2 ≤ L ^ 4) :
    |P.result y| ≤ Real.exp (-(L ^ 6)) := by
  refine Report.log_triple (S := fun x z t => table ((P.inner x).move z) t)
    (G := fun x => (P.inner x).first y) (H := P.second y) hy
    (fun x hx => (h.inner x hx).comparison) (fun x hx => (h.inner x hx).inner hy) ?_
    (h.outer hy)
  intro x hx
  rw [P.second_eq]
  exact (h.inner x hx).outer hy

end Column

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
