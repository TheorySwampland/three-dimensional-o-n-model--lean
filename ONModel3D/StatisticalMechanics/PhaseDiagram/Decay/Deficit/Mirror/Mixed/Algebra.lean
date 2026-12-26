module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Basic

/-! Elementary operations under the mixed norm, including restriction to the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open Table.Partition (size size_sq size_nonneg size_sum abs_sum_le)

variable {α β : Type} [DecidableEq β] {X : Finset α} {p : α → β} {F : α → ℝ}

theorem mass_mono {G : α → ℝ} (h : ∀ x ∈ X, |F x| ≤ |G x|) : mass X p F ≤ mass X p G := by
  refine le_of_sq_le_sq ?_ (mass_nonneg _ _ _)
  rw [mass_sq, mass_sq]
  exact sum_le_sum fun _ _ => pow_le_pow_left₀ (fiber_nonneg _)
    (sum_le_sum fun x hx => h x (mem_filter.1 hx).1) _

theorem mass_add (X : Finset α) (p : α → β) (F G : α → ℝ) :
    mass X p (fun x => F x + G x) ≤ mass X p F + mass X p G := by
  have hx (x) (h : x ∈ X) : p x ∈ X.image p := mem_image_of_mem p h
  rw [mass_eq_size hx, mass_eq_size hx, mass_eq_size hx]
  refine le_trans ?_ (Table.Partition.size_add _ _)
  refine Table.Partition.size_mono fun i => ?_
  rw [abs_of_nonneg (fiber_nonneg _), fiber, fiber, fiber, ← sum_add_distrib]
  exact sum_le_sum fun x _ => abs_add_le _ _

theorem mass_scale (X : Finset α) (p : α → β) (F : α → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    mass X p (fun x => c * F x) = c * mass X p F := by
  have hx (x) (h : x ∈ X) : p x ∈ X.image p := mem_image_of_mem p h
  rw [mass_eq_size hx, mass_eq_size hx, ← Table.Partition.size_const_mul hc]
  refine congrArg size (funext fun i => ?_)
  simp only [fiber, abs_mul, abs_of_nonneg hc, mul_sum]

theorem mass_abs (X : Finset α) (p : α → β) (F : α → ℝ) :
    mass X p (fun x => |F x|) = mass X p F := by
  simp only [mass, fiber, abs_abs]

theorem mass_filter (X : Finset α) (p : α → β) (F : α → ℝ) (P : α → Prop) [DecidablePred P] :
    mass X p (fun x => if P x then F x else 0) = mass (X.filter P) p F := by
  have hx (x) (h : x ∈ X) : p x ∈ X.image p := mem_image_of_mem p h
  rw [mass_eq_size hx, mass_eq_size (Y := X.image p) (fun x h => hx x (mem_filter.1 h).1)]
  refine congrArg size (funext fun i => ?_)
  rw [fiber, fiber, filter_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

theorem mass_zero (X : Finset α) (p : α → β) : mass X p (fun _ => 0) = 0 := by
  simp [mass,fiber]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
