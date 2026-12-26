module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Basic
public import Mathlib.Algebra.Order.Ring.GeomSum

/-! Triangle inequality in the mixed norm and summing contributions from dyadic diameter
classes in a box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset
open Table.Partition (size size_sq size_nonneg size_sum abs_sum_le)

variable {α β : Type} [DecidableEq β] {X : Finset α} {p : α → β} {F : α → ℝ}

variable {κ : Type} [DecidableEq κ] {s : Finset κ} {g : α → κ}

theorem fiber_slice (hg : ∀ x ∈ X, g x ∈ s) (p : α → β) (F : α → ℝ) (i : β) :
    fiber X p F i = ∑ j ∈ s, fiber (X.filter (fun x => g x = j)) p F i := by
  rw [fiber, ← sum_fiberwise_of_maps_to (s := X.filter fun x => p x = i) (g := g) (t := s)
    (fun x hx => hg x (mem_filter.1 hx).1)]
  exact sum_congr rfl fun j _ => by simp only [fiber, filter_filter, and_comm]

theorem mass_slice (hg : ∀ x ∈ X, g x ∈ s) (p : α → β) (F : α → ℝ) :
    mass X p F ≤ ∑ j ∈ s, mass (X.filter (fun x => g x = j)) p F := by
  let Y := X.image p
  have hy : ∀ x ∈ X, p x ∈ Y := fun _ h => mem_image_of_mem p h
  rw [mass_eq_size hy]
  simp only [fiber_slice hg p F]
  refine (size_sum s (fun j (i : ↥Y) => fiber (X.filter (fun x => g x = j)) p F i)).trans_eq ?_
  exact sum_congr rfl fun j _ =>
    (mass_eq_size (Y := Y) (fun x hx => hy x (mem_filter.1 hx).1) F).symm

/-- A geometric decrease in the square of the norm is enough to sum all the layers. -/
theorem mass_dyadic {m : ℕ} {d : α → ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hd : ∀ x ∈ X, d x ≤ m)
    (h : ∀ j ≤ m, mass (X.filter (fun x => d x = j)) p F ^ 2 ≤ C * (1/2:ℝ)^j) :
    mass X p F ^ 2 ≤ 16 * C := by
  have h₁ (j : ℕ) (hj : j ∈ range (m+1)) :
      mass (X.filter (fun x => d x = j)) p F ≤ Real.sqrt C * (3/4:ℝ)^j := by
    refine le_of_sq_le_sq ((h j (Nat.lt_succ_iff.1 (mem_range.1 hj))).trans ?_) (by positivity)
    rw [mul_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm j, pow_mul]
    gcongr
    norm_num
  have h₂ : ∑ j ∈ range (m+1), (3/4:ℝ)^j ≤ 4 := by
    rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) (m+1)]
  have h₃ : mass X p F ≤ Real.sqrt C * 4 := by
    refine (mass_slice (s := range (m+1)) (g := d)
      (fun x hx => mem_range.2 (Nat.lt_succ_of_le (hd x hx))) p F).trans ((sum_le_sum h₁).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _)
  exact (pow_le_pow_left₀ (mass_nonneg _ _ _) h₃ 2).trans_eq (by
    rw [mul_pow, Real.sq_sqrt hc]; ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
