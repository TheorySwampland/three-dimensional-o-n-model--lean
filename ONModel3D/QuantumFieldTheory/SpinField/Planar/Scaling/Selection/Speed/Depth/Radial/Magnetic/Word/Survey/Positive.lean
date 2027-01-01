module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment

/-! Only the true reference pair needs a lower bound at this
stage. All terminal probabilities are positive because each
private row is positive at every input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
open Meet.Mixing (mean)
variable [MeasurableSpace A] [MeasurableSingletonClass A] (p : Letters A)
local notation "V" => sites K Y w
local notation "T" => panel K Y m w

theorem mean_positive {S : Finset Site} {f : (↥S → A) → ℝ} (hf : ∀ x, 0 < f x) :
    0 < mean p S f := by
  have hx : ∃ x, 0 < entries p S x := by
    by_contra! hn
    have he : ∑ x, entries p S x ≤ 0 := sum_nonpos fun x _ => hn x
    rw [Meet.Reading.total] at he
    exact one_pos.not_ge he
  obtain ⟨x,hx⟩ := hx
  exact (mul_pos hx (hf x)).trans_le (single_le_sum
    (f := fun y => entries p S y * f y)
    (fun y _ => mul_nonneg MeasureTheory.measureReal_nonneg (hf y).le) (mem_univ x))

theorem positive_panel (hp : ∀ i, 0 < mean p V (reference K Y m w i)) :
    (T).Positive (mean p V) :=
  ⟨fun o _ => mean_positive p (joint_pos K Y w o),
    fun o i => mean_positive p (margin_pos K Y w o i),hp⟩

theorem complete_sum : ∑ o, mean p V (joint K Y w o) = 1 := by
  simp only [mean]
  rw [sum_comm]
  simp only [← mul_sum,joint_sum,mul_one,Meet.Reading.total]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
