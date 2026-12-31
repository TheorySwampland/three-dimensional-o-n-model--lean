module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Display

/-! Conditioning on a finite report. All identities remain valid if a
report has probability zero under one of the two laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Trace (mass conditional joint)

variable {X Y A : Type} [Fintype A] {p q : X → ℝ}
    {S : Finset X} {f : X → Y} {a : X → A}

private theorem row_mass (S : Finset X) (p : X → ℝ) (f : X → Y) (a : X → A) (y : Y) :
    ∑ b, mass S p (joint f a) (y,b) = mass S p f y := by
  simp only [mass,sum_filter,joint,Prod.mk.injEq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : f x = y <;> simp [h]

theorem row_control (hp : ∀ x ∈ S, 0 ≤ p x) (f : X → Y) (a : X → A) (y : Y) :
    (∀ b, 0 ≤ conditional S p f a y b) ∧
    (∑ b, conditional S p f a y b) ≤ 1 ∧
    ∀ b, mass S p f y * conditional S p f a y b = mass S p (joint f a) (y,b) := by
  have hm {Z : Type} (k : X → Z) (z : Z) : 0 ≤ mass S p k z :=
    sum_nonneg fun x hx => hp _ (mem_filter.mp hx).1
  have h (b : A) : 0 ≤ mass S p (joint f a) (y,b) := hm _ _
  have hy : 0 ≤ mass S p f y := sum_nonneg fun x hx => hp _ (mem_filter.mp hx).1
  refine ⟨fun b => div_nonneg (h b) hy,?_,?_⟩
  · simp only [conditional,← sum_div,row_mass]
    by_cases hz : mass S p f y = 0
    · simp [hz]
    rw [div_self hz]
  intro b
  by_cases hz : mass S p f y = 0
  · rw [hz,zero_mul]
    refine le_antisymm (h b) ?_
    exact (single_le_sum (f := fun j => mass S p (joint f a) (y,j))
      (fun j _ => h j) (mem_univ b)).trans_eq ((row_mass ..).trans hz)
  exact mul_div_cancel₀ _ hz

theorem row_change (S : Finset X) (p q : X → ℝ) (f : X → Y) (a : X → A) :
    ∑ y ∈ S.image f, ∑ b, |mass S p (joint f a) (y,b) - mass S q (joint f a) (y,b)| ≤
      ∑ x ∈ S, |p x - q x| := by
  let d := fun x => |p x - q x|
  have ht (y : Y) (b : A) :
      |mass S p (joint f a) (y,b) - mass S q (joint f a) (y,b)| ≤
        mass S d (joint f a) (y,b) := by
    rw [mass,mass,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum (fun y _ => sum_le_sum fun b _ => ht y b)).trans_eq ?_
  simp only [row_mass]
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) d

theorem key_change (S : Finset X) (p q : X → ℝ) (f : X → Y) :
    ∑ y ∈ S.image f, |mass S p f y - mass S q f y| ≤ ∑ x ∈ S, |p x - q x| := by
  let d := fun x => |p x - q x|
  have h (y : Y) : |mass S p f y - mass S q f y| ≤ mass S d f y := by
    rw [mass,mass,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  refine (sum_le_sum (fun y _ => h y)).trans_eq ?_
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
