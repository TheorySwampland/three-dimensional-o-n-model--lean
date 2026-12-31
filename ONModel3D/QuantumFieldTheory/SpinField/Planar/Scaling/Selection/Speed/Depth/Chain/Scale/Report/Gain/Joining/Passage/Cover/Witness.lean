module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Prediction
import Mathlib.Tactic.Linarith

/-! A bounded test for conditional variation. Its conditional average
vanishes on the short record for every fixed choice of the long record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Finset Trace
open scoped Classical

variable {X Y Z A R : Type} [Fintype X] [Fintype A] {p : X → ℝ}

theorem average_le (hp : ∀ x ∈ univ, 0 < p x) (f : X → Y) (a : X → A)
    (x : X) (u : A → ℝ) (hu : ∀ b, |u b| ≤ 1) :
    |∑ b, conditional univ p f a (f x) b * u b| ≤ 1 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans_eq
    (conditional_total hp (mem_image_of_mem f (mem_univ x)) a))
  intro b _
  have h : 0 ≤ conditional univ p f a (f x) b :=
    div_nonneg (sum_nonneg fun i _ => (hp i (mem_univ i)).le)
      (mass_positive hp (mem_image_of_mem f (mem_univ x))).le
  rw [abs_mul,abs_of_nonneg h]
  exact mul_le_of_le_one_right h (hu b)

theorem witness (hp : ∀ x ∈ univ, 0 < p x) (f : X → Y) (a : X → A) (g : Y → Z) :
    ∃ ψ : Y → A → ℝ, (∀ x b, |ψ (f x) b| ≤ 2) ∧
      (∀ x, ∑ b, conditional univ p (g ∘ f) a (g (f x)) b * ψ (f x) b = 0) ∧
      cost univ p f a g = ∑ x, p x * ψ (f x) (a x) := by
  let d (y : Y) (b : A) := conditional univ p f a y b - conditional univ p (g ∘ f) a (g y) b
  let φ (y : Y) (b : A) := if 0 ≤ d y b then (1:ℝ) else -1
  let k (y : Y) := ∑ b, conditional univ p (g ∘ f) a (g y) b * φ y b
  have hφ (y b) : |φ y b| ≤ 1 := by unfold φ; split <;> simp
  refine ⟨fun y b => φ y b - k y,?_,?_,?_⟩
  · intro x b
    exact (abs_sub _ _).trans ((add_le_add (hφ _ _)
      (average_le hp (g ∘ f) a x (φ (f x)) (hφ _))).trans_eq (by norm_num))
  · intro x
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    have h := conditional_total hp (mem_image_of_mem (g ∘ f) (mem_univ x)) a
    rw [Function.comp_apply] at h
    rw [h,one_mul]
    exact sub_self _
  have hd (y b) : |d y b| = d y b * φ y b := by
    unfold φ
    split
    · next h => rw [abs_of_nonneg h,mul_one]
    · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  refine Eq.trans ?_ (condition_mean hp f a (fun u => φ u.1 u.2 - k u.1))
  refine sum_congr rfl fun x _ => congrArg (p x * ·) ?_
  change (∑ b, |d (f x) b|) = _
  simp only [hd,d,sub_mul,mul_sub,sum_sub_distrib,← sum_mul]
  rw [conditional_total hp (mem_image_of_mem f (mem_univ x)) a,one_mul]

theorem two (hp : ∀ x ∈ univ, 0 < p x) (ht : ∑ x, p x = 1) (f : X → Y)
    (a : X → A) (g : Y → Z) : cost univ p f a g ≤ 2 := by
  obtain ⟨ψ,hψ,_,he⟩ := witness hp f a g
  rw [he]
  refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (hψ x (a x))) (hp x hx).le).trans_eq ?_
  rw [← sum_mul,ht,one_mul]

theorem factor [Nonempty X] (f : X → Y) (u : X → R)
    (h : ∀ x y, f x = f y → u x = u y) :
    ∃ r : Y → X, (∀ x, f (r (f x)) = f x ∧ u (r (f x)) = u x) := by
  have ht (y : Y) : ∃ x : X, y ∈ Set.range f → f x = y := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨x,hx⟩ := hy
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.choice inferInstance,fun hz => (hy hz).elim⟩
  choose r hr using ht
  exact ⟨r,fun x => ⟨hr _ ⟨x,rfl⟩,h _ _ (hr _ ⟨x,rfl⟩)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
