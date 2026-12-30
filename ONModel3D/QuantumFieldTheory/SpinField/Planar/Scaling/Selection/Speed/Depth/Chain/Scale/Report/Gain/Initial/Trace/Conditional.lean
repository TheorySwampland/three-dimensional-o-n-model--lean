module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.View
import Mathlib.Tactic.FieldSimp

/-! Exact conditional laws on a finite table, with no choice of a probability at an unattained key. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset
open scoped Classical

variable {X Y A : Type} {S : Finset X} {p : X → ℝ} {f : X → Y} {a : X → A}

def joint (f : X → Y) (a : X → A) (x : X) := (f x,a x)

/-- A new symbol admits all its values at each attainable prior. -/
def Fresh (S : Finset X) (f : X → Y) (a : X → A) : Prop :=
  ∀ x ∈ S, ∀ b, ∃ z ∈ S, f z = f x ∧ a z = b

theorem Fresh.map {Z : Type} (h : Fresh S f a) (k : Y → Z) :
    Fresh S (k ∘ f) a := by
  intro x hx b
  obtain ⟨w,hw,he,hb⟩ := h x hx b
  exact ⟨w,hw,congrArg k he,hb⟩

def conditional (S : Finset X) (p : X → ℝ) (f : X → Y) (a : X → A) (y : Y) (b : A) :=
  mass S p (joint f a) (y,b) / mass S p f y

private theorem reached {y : Y} {z : X} (hz : z ∈ S) (h : f z = y) :
    y ∈ S.image f := mem_image.mpr ⟨z,hz,h⟩

theorem conditional_pos (hp : ∀ x ∈ S, 0 < p x) (h : Fresh S f a)
    {y : Y} (hy : y ∈ S.image f) (b : A) : 0 < conditional S p f a y b :=
  div_pos (mass_positive hp (by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨z,hz,he,hb⟩ := h x hx b
    exact reached hz (Prod.ext he hb))) (mass_positive hp hy)

theorem mass_times (hp : ∀ x ∈ S, 0 < p x) {y : Y} (hy : y ∈ S.image f) (a : X → A) (b : A) :
    mass S p f y * conditional S p f a y b = mass S p (joint f a) (y,b) :=
  mul_div_cancel₀ _ (mass_positive hp hy).ne'

private theorem subfiber (S : Finset X) (p : X → ℝ) (f : X → Y) (a : X → A) (y : Y) (b : A) :
    mass S p (joint f a) (y,b) = ∑ x ∈ S with f x = y, if a x = b then p x else 0 := by
  rw [mass,sum_filter,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = y <;> simp [joint,h]

theorem condition_one (hp : ∀ x ∈ S, 0 < p x) (f : X → Y) (a : X → A)
    (b : A) (φ : Y → ℝ) :
    (∑ x ∈ S, p x * (conditional S p f a (f x) b * φ (f x))) =
      ∑ x ∈ S, p x * ((if a x = b then 1 else 0) * φ (f x)) := by
  rw [← mass_sum S p f (fun y => conditional S p f a y b * φ y)]
  refine (sum_congr rfl (g := fun y => ∑ x ∈ S with f x = y,
      p x * ((if a x = b then 1 else 0) * φ (f x))) ?_).trans ?_
  · intro y hy
    rw [← mul_assoc,mass_times hp hy,subfiber,sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2]
    split <;> simp
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _

variable [Fintype A]

theorem conditional_total (hp : ∀ x ∈ S, 0 < p x) {y : Y} (hy : y ∈ S.image f) (a : X → A) :
    ∑ b, conditional S p f a y b = 1 := by
  apply mul_left_cancel₀ (mass_positive hp hy).ne'
  rw [mul_sum,mul_one]
  simp_rw [mass_times hp hy,subfiber]
  rw [sum_comm]
  simp [mass]

theorem condition_mean (hp : ∀ x ∈ S, 0 < p x) (f : X → Y) (a : X → A) (φ : Y × A → ℝ) :
    (∑ x ∈ S, p x * ∑ b, conditional S p f a (f x) b * φ (f x,b)) =
      ∑ x ∈ S, p x * φ (joint f a x) := by
  simp only [mul_sum]
  rw [sum_comm]
  have he (b : A) := condition_one hp f a b (fun y => φ (y,b))
  simp_rw [he]
  rw [sum_comm]
  simp [joint]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
