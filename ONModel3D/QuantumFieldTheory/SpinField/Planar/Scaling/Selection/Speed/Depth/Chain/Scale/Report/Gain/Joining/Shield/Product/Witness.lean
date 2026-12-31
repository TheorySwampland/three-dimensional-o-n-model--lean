module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Display
import Mathlib.Tactic.Linarith

/-! A representative of a finite reading is measured in half total
variation. Its cost under the two posteriors is bounded by the full
row distance, with no positivity assumption on the report atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Raw (Reading)
open Trace (conditional cost)

variable {Ω X Y Z A : Type} [MeasurableSpace Ω] [Fintype A]
    {μ ν : Measure Ω} {p q : A → ℝ}

private theorem row_test (h : ∑ i, p i = ∑ i, q i) (t : A → ℝ)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) :
    2 * ((∑ i, p i * t i) - ∑ i, q i * t i) ≤ ∑ i, |p i - q i| := by
  have he : (∑ i, (p i - q i)) = 0 := by rw [sum_sub_distrib,h,sub_self]
  rw [← sub_zero (2 * _),← he,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul]
  rcases le_total (p i) (q i) with hu|hu
  · have hv := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (ht i).1
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith
  have hv := mul_le_of_le_one_right (sub_nonneg.mpr hu) (ht i).2
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

theorem reading_bound [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : Reading Ω) (a : Ω → A) (ha : ∀ x y, a x = a y → u.view x = u.view y)
    (hp : ∀ t : A → ℝ, (∫ x, t (a x) ∂μ) = ∑ i, p i * t i)
    (hq : ∀ t : A → ℝ, (∫ x, t (a x) ∂ν) = ∑ i, q i * t i) :
    2 * u.distance μ ν ≤ ∑ i, |p i - q i| := by
  obtain ⟨f,hf,hr,he⟩ := u.witness (μ := μ) (ν := ν)
  have aux (i : A) : ∃ b ∈ Set.Icc (0:ℝ) 1, ∀ x, a x = i → f x = b := by
    by_cases hi : ∃ x, a x = i
    · obtain ⟨x,rfl⟩ := hi
      exact ⟨f x,⟨hf.lower x,hf.upper x⟩,fun y h => hr y x (ha y x h)⟩
    exact ⟨0,⟨le_rfl,zero_le_one⟩,fun x h => (hi ⟨x,h⟩).elim⟩
  choose t ht hc using aux
  have hf' : f = fun x => t (a x) := funext fun x => hc _ x rfl
  have he' : ∑ i, p i = ∑ i, q i := by
    have h₁ := hp (fun _ => 1)
    have h₂ := hq (fun _ => 1)
    simp only [integral_const,probReal_univ,one_smul,mul_one] at h₁ h₂
    exact h₁.symm.trans h₂
  rw [he,hf',hp t,hq t]
  exact row_test he' t ht

variable [Fintype X] {r : Ω → X} {w : X → ℝ}
    {f : X → Y} {a : X → A} {g : Y → Z}

theorem Display.distance [IsFiniteMeasure μ] (h : Display μ r w)
    (u : Reading Ω) (ha : ∀ x y, a (r x) = a (r y) → u.view x = u.view y)
    (P Q : Ω → Measure Ω) [∀ x, IsProbabilityMeasure (P x)] [∀ x, IsProbabilityMeasure (Q x)]
    (hp : ∀ x, P x = slice μ r f (f (r x)))
    (hq : ∀ x, Q x = slice μ r (g ∘ f) (g (f (r x)))) :
    2 * (∫ x, u.distance (P x) (Q x) ∂μ) ≤ cost univ w f a g := by
  let d (x : X) := ∑ b, |conditional univ w f a (f x) b -
    conditional univ w (g ∘ f) a (g (f x)) b|
  have hi : Integrable (fun x => d (r x)) μ :=
    Integrable.of_bound (h.measurable d).aestronglyMeasurable (∑ i, ‖d i‖)
      (.of_forall fun x => single_le_sum (f := fun i => ‖d i‖)
        (fun i _ => norm_nonneg _) (mem_univ (r x)))
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg ?_ hi ?_).trans_eq (h.law d)
  · exact .of_forall fun _ => mul_nonneg (by norm_num)
      (div_nonneg tvDist_nonneg (by norm_num))
  apply Filter.Eventually.of_forall
  intro x
  exact reading_bound u (a ∘ r) ha
    (p := conditional univ w f a (f (r x)))
    (q := conditional univ w (g ∘ f) a (g (f (r x))))
    (μ := P x) (ν := Q x) (fun t => by rw [hp]; exact h.row _ _ _ t)
    (fun t => by rw [hq]; exact h.row _ _ _ t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
