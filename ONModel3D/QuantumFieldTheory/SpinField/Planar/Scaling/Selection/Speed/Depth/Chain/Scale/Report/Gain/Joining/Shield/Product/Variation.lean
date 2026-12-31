module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Atom
import Mathlib.Tactic.Linarith

/-! The conditional error of a finite middle-band report is
four-Lipschitz in the law of the complete local observation.
The estimate is independent of the number of private letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Trace (mass mass_sum conditional joint cost)

variable {X Y Z A : Type} [Fintype A] {p q : X → ℝ}
    {S : Finset X} {f : X → Y} {a : X → A}

private theorem row_triangle {u v : ℝ} {x y s t : A → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : ∀ b, 0 ≤ t b) (ht' : ∑ b, t b ≤ 1) :
    u * ∑ b, |x b - s b| ≤
      v * ∑ b, |y b - t b| + (∑ b, |u*x b - v*y b|) +
        u * ∑ b, |s b - t b| + |u-v| := by
  have hw : |u-v| * ∑ b, t b ≤ |u-v| := mul_le_of_le_one_right (abs_nonneg _) ht'
  refine le_trans ?_ (add_le_add le_rfl hw)
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have h₁ := abs_sub_le (u*x b) (v*y b) (u*s b)
  have h₂ := abs_sub_le (v*y b) (v*t b) (u*s b)
  have h₃ := abs_sub_le (u*s b) (u*t b) (v*t b)
  rw [← mul_sub,abs_mul,abs_of_nonneg hu] at h₁
  rw [← mul_sub,abs_mul,abs_of_nonneg hv] at h₂
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg (ht b)] at h₃
  rw [abs_sub_comm (v*t b)] at h₂
  linarith only [h₁,h₂,h₃]

private theorem perturb (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (f : X → Y) (a : X → A) (s t : Y → A → ℝ) (ht : ∀ y b, 0 ≤ t y b)
    (ht' : ∀ y, ∑ b, t y b ≤ 1) :
    ∑ x ∈ S, p x * ∑ b, |conditional S p f a (f x) b - s (f x) b| ≤
      (∑ x ∈ S, q x * ∑ b, |conditional S q f a (f x) b - t (f x) b|) +
      (∑ x ∈ S, p x * ∑ b, |s (f x) b - t (f x) b|) + 2 * ∑ x ∈ S, |p x - q x| := by
  have hu (y : Y) : 0 ≤ mass S p f y := sum_nonneg fun x hx => hp _ (mem_filter.mp hx).1
  have hv (y : Y) : 0 ≤ mass S q f y := sum_nonneg fun x hx => hq _ (mem_filter.mp hx).1
  have he (y : Y) := row_triangle (x := conditional S p f a y) (y := conditional S q f a y)
    (s := s y) (hu y) (hv y) (ht y) (ht' y)
  have h := sum_le_sum (s := S.image f) fun y _ => he y
  simp only [sum_add_distrib,(row_control hp f a _).2.2,(row_control hq f a _).2.2] at h
  rw [mass_sum S p f (fun y => ∑ b, |conditional S p f a y b - s y b|),
    mass_sum S q f (fun y => ∑ b, |conditional S q f a y b - t y b|),
    mass_sum S p f (fun y => ∑ b, |s y b - t y b|)] at h
  linarith only [h,row_change S p q f a,key_change S p q f]

theorem cost_change (hp : ∀ x ∈ S, 0 ≤ p x) (hq : ∀ x ∈ S, 0 ≤ q x)
    (f : X → Y) (a : X → A) (g : Y → Z) :
    cost S p f a g ≤ cost S q f a g + 4 * ∑ x ∈ S, |p x - q x| := by
  let s := conditional S p (g ∘ f) a
  let t := conditional S q (g ∘ f) a
  have ht y := (row_control hq (g ∘ f) a y).1
  have hu y := (row_control hq (g ∘ f) a y).2.1
  have h := perturb hp hq (g ∘ f) a t t ht hu
  have hh := perturb hp hq f a (s ∘ g) (t ∘ g) (fun y => ht _) (fun y => hu _)
  simp only [t,s,Function.comp_apply,sub_self,abs_zero,sum_const_zero,mul_zero,zero_add] at h hh
  unfold cost
  linarith only [h,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
