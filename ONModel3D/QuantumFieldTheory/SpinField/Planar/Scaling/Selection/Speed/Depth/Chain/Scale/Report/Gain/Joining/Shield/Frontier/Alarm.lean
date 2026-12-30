module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Moment

/-! A single sample suffices for the union over
all candidate lists. The same event may be integrated against
an additional bounded exterior observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}

variable {P : Finset (Finset T)}

def triggered (P : Finset (Finset T)) (J : T → Ω → ℝ) : Set Ω :=
  ⋃ S ∈ P, ⋂ i ∈ S, {x | J i x = 1}

def alarm (P : Finset (Finset T)) (J : T → Ω → ℝ) : Ω → ℝ :=
  (triggered P J).indicator fun _ => 1

omit [MeasurableSpace Ω] in
theorem mem_triggered {x : Ω} :
    x ∈ triggered P J ↔ ∃ S ∈ P, ∀ i ∈ S, J i x = 1 := by
  simp [triggered]

theorem measurable_triggered (h : ∀ i, Bounded (J i)) (P : Finset (Finset T)) :
    MeasurableSet (triggered P J) :=
  P.measurableSet_biUnion fun S _ => S.measurableSet_biInter fun i _ =>
    (h i).measurable (measurableSet_singleton 1)

theorem bounded_alarm (h : ∀ i, Bounded (J i)) (P : Finset (Finset T)) :
    Bounded (alarm P J) := by
  refine ⟨measurable_const.indicator (measurable_triggered h P),?_,?_⟩ <;>
    intro x <;> by_cases hx : x ∈ triggered P J <;> simp [alarm,hx]

theorem alarm_le (h : ∀ i, Bounded (J i)) (P : Finset (Finset T)) (x : Ω) :
    alarm P J x ≤ ∑ S ∈ P, reading S J x := by
  have hn : ∀ S ∈ P, 0 ≤ reading S J x := fun S _ =>
    (bounded_reading (I := S) fun i _ => h i).lower x
  by_cases hx : x ∈ triggered P J
  · obtain ⟨S,hs,he⟩ := mem_triggered.mp hx
    have hr : reading S J x = 1 := prod_eq_one he
    exact (bounded_alarm h P).upper x |>.trans (hr.ge.trans (single_le_sum hn hs))
  rw [alarm,Set.indicator_of_notMem hx]
  exact sum_nonneg hn

variable [IsFiniteMeasure μ]

theorem alarm_mean (h : ∀ i, Bounded (J i)) (P : Finset (Finset T)) :
    (∫ x, alarm P J x ∂μ) ≤ ∑ S ∈ P, moment μ J S := by
  have hi : ∀ S ∈ P, Integrable (reading S J) μ := fun S _ =>
    (bounded_reading (I := S) fun i _ => h i).integrable μ
  unfold moment
  rw [← integral_finsetSum _ hi]
  exact integral_mono ((bounded_alarm h P).integrable μ) (integrable_finsetSum _ hi)
    (alarm_le h P)

theorem alarm_mul (h : ∀ i, Bounded (J i)) (P : Finset (Finset T)) (hf : Bounded f) :
    (∫ x, alarm P J x * f x ∂μ) ≤ ∑ S ∈ P, ∫ x, reading S J x * f x ∂μ := by
  have hi : ∀ S ∈ P, Integrable (fun x => reading S J x * f x) μ := fun S _ =>
    ((bounded_reading (I := S) fun i _ => h i).mul hf).integrable μ
  rw [← integral_finsetSum _ hi]
  refine integral_mono (((bounded_alarm h P).mul hf).integrable μ) (integrable_finsetSum _ hi)
    fun x => ?_
  simpa only [sum_mul] using mul_le_mul_of_nonneg_right (alarm_le h P x) (hf.lower x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
