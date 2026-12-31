module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Exchange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Choose the replacement of the right test without reference to
the left test. The comparison with the original law costs at most
the sum of the absolute mass errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

variable {X Y : Type} {p f g : X → ℝ} {key : X → Y} {mix : X → X → X}

variable [Fintype X]

def prediction (key : X → Y) (p g : X → ℝ) (t : Y) := average p g (fiber key t)

theorem Exchange.on_fiber (h : Exchange key p f g mix) (hp : ∀ x, 0 < p x) (t : Y) :
    ∑ x ∈ fiber key t, p x * (f x * g x) =
      ∑ x ∈ fiber key t, p x * (f x * prediction key p g (key x)) := by
  by_cases hs : (fiber key t).Nonempty
  · have ht : 0 < ∑ x ∈ fiber key t, p x := sum_pos (fun x _ => hp x) hs
    calc
      _ = (∑ x ∈ fiber key t, p x * f x) * prediction key p g t := by
        rw [prediction,average,← mul_div_assoc,← h.factor,mul_div_cancel_right₀ _ ht.ne']
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun x hx => ?_
        rw [mul_assoc,(mem_filter.mp hx).2]
  · simp only [not_nonempty_iff_eq_empty.mp hs,sum_empty]

variable [Fintype Y]

theorem Exchange.equal (h : Exchange key p f g mix) (hp : ∀ x, 0 < p x) :
    ∑ x, p x * (f x * g x) = ∑ x, p x * (f x * prediction key p g (key x)) := by
  have he (φ : X → ℝ) : ∑ x, φ x = ∑ t, ∑ x ∈ fiber key t, φ x :=
    (sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := key) (fun _ _ => mem_univ _) φ).symm
  rw [he,he (fun x => p x * (f x * prediction key p g (key x)))]
  exact sum_congr rfl fun t _ => h.on_fiber hp t

theorem Exchange.compare (h : Exchange key p f g mix) (hp : ∀ x, 0 < p x)
    (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) (hg : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) (q : X → ℝ) :
    |(∑ x, q x * (f x * g x)) - ∑ x, q x * (f x * prediction key p g (key x))| ≤
      ∑ x, |q x - p x| := by
  let u := prediction key p g
  have he := h.equal hp
  have hz : (∑ x, p x * (f x * g x)) - ∑ x, p x * (f x * prediction key p g (key x)) = 0 :=
    sub_eq_zero.mpr he
  rw [← sub_zero ((∑ x, q x * (f x * g x)) - _),← hz]
  simp only [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun x _ => ?_)
  have hu : u (key x) ∈ Set.Icc (0:ℝ) 1 := average_mem (fun z => (hp z).le) hg _
  have h₁ : |g x - u (key x)| ≤ 1 := abs_le.mpr
    ⟨by linarith only [(hg x).1,hu.2],by linarith only [(hg x).2,hu.1]⟩
  rw [show q x * (f x * g x) - q x * (f x * u (key x)) -
      (p x * (f x * g x) - p x * (f x * u (key x))) =
      (q x - p x) * (f x * (g x - u (key x))) by ring,abs_mul,abs_mul,abs_of_nonneg (hf x).1]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((mul_le_of_le_one_right (hf x).1 h₁).trans (hf x).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
