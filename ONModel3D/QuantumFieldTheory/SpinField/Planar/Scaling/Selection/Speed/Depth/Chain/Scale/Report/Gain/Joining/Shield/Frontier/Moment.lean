module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Batch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Products of bounded observations on one sample.
The samples may contain real spins. Only the list of observations
is required to be finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}

structure Bounded (f : Ω → ℝ) : Prop where
  measurable : Measurable f
  lower : ∀ x, 0 ≤ f x
  upper : ∀ x, f x ≤ 1

theorem Bounded.integrable (h : Bounded f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ :=
  (integrable_const (1:ℝ)).mono' h.measurable.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (h.lower x)]
    exact h.upper x)

theorem Bounded.mul {g : Ω → ℝ} (h : Bounded f) (k : Bounded g) :
    Bounded (fun x => f x * g x) :=
  ⟨h.measurable.mul k.measurable,fun x => mul_nonneg (h.lower x) (k.lower x),
    fun x => (mul_le_of_le_one_right (h.lower x) (k.upper x)).trans (h.upper x)⟩

def reading (I : Finset T) (g : T → Ω → ℝ) (x : Ω) : ℝ := ∏ i ∈ I, g i x

theorem bounded_reading (h : ∀ i ∈ I, Bounded (g i)) : Bounded (reading I g) :=
  ⟨I.measurable_fun_prod (f := g) (fun i hi => (h i hi).measurable),
    fun x => prod_nonneg fun i hi => (h i hi).lower x,
    fun x => prod_le_one₀ (fun i hi => (h i hi).lower x) (fun i hi => (h i hi).upper x)⟩

theorem reading_anti (h : ∀ i ∈ I, Bounded (g i)) (hs : S ⊆ I) (x : Ω) :
    reading I g x ≤ reading S g x :=
  prod_le_prod_of_subset_of_le_one₀ hs (fun i hi => (h i hi).lower x)
    (fun i hi _ => (h i hi).upper x)

omit [MeasurableSpace Ω] in
theorem reading_insert (he : e ∉ I) (g : T → Ω → ℝ) (x : Ω) :
    reading (insert e I) g x = g e x * reading I g x :=
  prod_insert he

omit [MeasurableSpace Ω] in
theorem reading_update (he : e ∉ I) (g : T → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    reading (insert e I) (Function.update g e f) x = f x * reading I g x := by
  rw [reading_insert he,Function.update_self]
  exact congrArg (f x * ·) (prod_congr rfl fun i hi => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi he)])

omit [MeasurableSpace Ω] in
theorem reading_union (h : Disjoint I O) (g : T → Ω → ℝ) (x : Ω) :
    reading (I ∪ O) g x = reading I g x * reading O g x :=
  prod_union h

def moment (μ : Measure Ω) (J : T → Ω → ℝ) (I : Finset T) : ℝ :=
  ∫ x, reading I J x ∂μ

def mixed (μ : Measure Ω) (J g : T → Ω → ℝ) (I O : Finset T) : ℝ :=
  ∫ x, reading I J x * reading O g x ∂μ

theorem mixed_done (μ : Measure Ω) (J g : T → Ω → ℝ) (O : Finset T) :
    mixed μ J g ∅ O = moment μ g O := by
  simp [mixed,moment,reading]

theorem mixed_fresh (μ : Measure Ω) (J g : T → Ω → ℝ) (I : Finset T) :
    mixed μ J g I ∅ = moment μ J I := by
  simp [mixed,moment,reading]

theorem mixed_union (μ : Measure Ω) (J g : T → Ω → ℝ) (h : Disjoint I O) :
    mixed μ J g I O = moment μ (fun i => if i ∈ I then J i else g i) (I ∪ O) := by
  unfold mixed moment
  congr 1
  funext x
  rw [reading_union h]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [hi]
  exact prod_congr rfl fun i hi => by simp [disjoint_right.mp h hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
