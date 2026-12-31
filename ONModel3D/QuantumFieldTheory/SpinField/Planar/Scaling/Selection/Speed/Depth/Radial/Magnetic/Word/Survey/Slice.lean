module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Weighted

/-! Choose the sign of each coefficient independently before
running the bounded trial. Its determinant controls the total
variation with no factor from the number of output words. -/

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
variable (u : Finset (Index w)) (i : Index w) (f : Record Y w A → ℝ)

local notation "V" => sites K Y w

open WordJet (Direction)
open PowerSeries
open Density (mass)
open Meet.Reading (project)
variable [MeasurableSpace A] [MeasurableSingletonClass A] (q : Letters A)
    {S T : Finset Site}

theorem push_project (h : S ⊆ T) : Cross.Push (entries q T) (entries q S) (project h) := by
  intro g
  rw [← sum_fiberwise _ (project h)]
  refine sum_congr rfl fun x _ => ?_
  have he : ∑ y with project h y = x, entries q T y = entries q S x :=
    Meet.Reading.fiber q.toMeasure h x
  rw [← he,sum_mul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

variable (h : sites K Y w ⊆ T) (F : (↥T → A) → Direction)

local notation "P" => Cross.pair (entries q T) (draw K Y w i ∘ project h)

theorem trial_base (z : Output Y w A i) :
    Cross.base P Prod.fst z = mass (singleDraw K Y w i) q z := by
  rw [Cross.base_prod]
  exact push_project q h (singleDraw K Y w i z)

omit [MeasurableSingletonClass A] in
def divided (U : ((↥V → A) → ℝ) → Direction) (o : Record Y w A) :=
  C (mass (singleDraw K Y w i) q (o i))⁻¹ * defect K Y m w u i U o

def polarity (x : ℝ) : ℝ := if x < 0 then -1 else 1

theorem polarity_le (x : ℝ) : |polarity x| ≤ 1 := by
  unfold polarity
  split <;> simp

theorem polarity_mul (x : ℝ) : polarity x * x = |x| := by
  unfold polarity
  split
  · rw [abs_of_neg ‹_›,neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt ‹_›),one_mul]

theorem trial_sum (k : ℕ) :
    ∃ f : Record Y w A → ℝ, (∀ o, |f o| ≤ 1) ∧
      coeff k (Cross.determinant P Prod.fst (F ∘ Prod.snd)
        (marker K Y m w i ∘ project h ∘ Prod.snd) (trial K Y m w u i f (project h))) =
      ∑ o, |coeff k (divided K Y m w u i q (weighted (entries q T) (project h) F) o)| := by
  refine ⟨fun o => polarity (coeff k (divided K Y m w u i q
    (weighted (entries q T) (project h) F) o)),fun _ => polarity_le _,?_⟩
  rw [trial_det,map_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [trial_base,mul_assoc,coeff_C_mul]
  exact polarity_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
