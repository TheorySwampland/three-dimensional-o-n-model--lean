module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Place
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac

/-! The integral over trees for finitely supported measures as a finite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset MeasureTheory
open scoped ENNReal

variable {V X : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The points of `s`, each with the mass `c`. -/
def points (c : ℝ≥0∞) (s : Finset X) : Measure X := c • ∑ y ∈ s, Measure.dirac y

theorem lintegral_points (c : ℝ≥0∞) (s : Finset X) (f : X → ℝ≥0∞) :
    ∫⁻ y, f y ∂points c s = c * ∑ y ∈ s, f y := by
  rw [points, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp

instance (c : ℝ≥0∞) [hc : Fact (c ≠ ∞)] (s : Finset X) : IsFiniteMeasure (points c s) := by
  refine ⟨?_⟩
  have h := lintegral_points c s fun _ => 1
  rw [lintegral_one] at h
  rw [h]
  exact ENNReal.mul_lt_top hc.out.lt_top (by simp)

/-- The places of the points in `A`, the others stay. -/
def places [DecidableEq X] (s : V → Finset X) (A : Finset V) (x : V → X) : Finset (V → X) :=
  Fintype.piFinset fun v => if v ∈ A then s v else {x v}

variable [DecidableEq X] {s : V → Finset X}

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem mem_places {A : Finset V} {x z : V → X} :
    z ∈ places s A x ↔ ∀ v, (v ∈ A → z v ∈ s v) ∧ (v ∉ A → z v = x v) := by
  rw [places, Fintype.mem_piFinset]
  refine forall_congr' fun v => ?_
  by_cases h : v ∈ A <;> simp [h]

theorem lmarginal_points {c : V → ℝ≥0∞} [∀ v, Fact (c v ≠ ∞)] {f : (V → X) → ℝ≥0∞}
    (hf : Measurable f) (A : Finset V) (x : V → X) :
    (∫⋯∫⁻_A, f ∂fun v => points (c v) (s v)) x = (∏ v ∈ A, c v) * ∑ z ∈ places s A x, f z := by
  induction A using Finset.induction_on generalizing x with
  | empty =>
    have : places s ∅ x = {x} := by
      ext z
      rw [mem_places, mem_singleton]
      exact ⟨fun h => funext fun v => (h v).2 (notMem_empty v), fun h v => by simp [h]⟩
    rw [this]
    simp
  | insert i A hi ih =>
    rw [lmarginal_insert f hf hi, lintegral_points, prod_insert hi, mul_assoc]
    congr 1
    simp only [ih, ← mul_sum]
    congr 1
    rw [← sum_fiberwise_of_maps_to (s := places s (insert i A) x) (t := s i) (g := fun z => z i)
      fun z hz => (mem_places.mp hz i).1 (mem_insert_self i A)]
    refine sum_congr rfl fun y hy => sum_congr (ext fun z => ?_) fun _ _ => rfl
    rw [mem_filter, mem_places, mem_places]
    constructor
    · intro h
      have h0 : z i = y := by simpa using (h i).2 hi
      refine ⟨fun v => ⟨fun hv => ?_, fun hv => ?_⟩, h0⟩
      · rcases mem_insert.mp hv with rfl | hv
        · exact h0 ▸ hy
        · exact (h v).1 hv
      · rw [mem_insert, not_or] at hv
        rw [(h v).2 hv.2, Function.update_of_ne hv.1]
    · rintro ⟨h, h0⟩ v
      refine ⟨fun hv => (h v).1 (mem_insert_of_mem hv), fun hv => ?_⟩
      by_cases hvi : v = i
      · subst hvi
        rw [h0, Function.update_self]
      · rw [Function.update_of_ne hvi]
        exact (h v).2 fun h' => (mem_insert.mp h').elim hvi hv

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
