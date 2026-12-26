module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge.Direction

/-! Fixed-table Ginibre positivity, centerstep/strand.md (5). For each
numbered copy the two directions have the same half-biased weight.
Its signed contribution is therefore an exact square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge

open PhaseDiagram Finset
open XY.Current.Label (sign)
open Arrow (mergedDiff)
open scoped Classical

theorem sum_products {A B : Type} [Fintype A] [Fintype B] (f : A → ℝ) (g : A → B → ℝ) :
    (∑ d : A × A, f d.1 * f d.2 * ∑ j, g d.1 j * g d.2 j) =
      ∑ j, (∑ x, f x * g x j)^2 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, sq, sum_mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

variable {V E : Type} [Fintype E]

theorem mergedDiff_eq (u v : E → V) (J t : E → ℝ) (n : E → ℕ) (e : E) :
    mergedDiff u v J t n e =
      intensity J n * ∑ j : Fin (n e),
        (∑ x : Orientation n, half u v t x * sign (x e j))^2 := by
  rw [mergedDiff, sum_colored u v J t n (fun z => Arrow.delta z e),
    ← sum_products (half (n := n) u v t) (fun x j => (sign (x e j) : ℝ))]
  congr 1
  refine (Fintype.sum_equiv (combine n) _ _ ?_).symm
  rintro ⟨x, y⟩
  rw [half_mul, delta_combine]

theorem mergedDiff_nonneg (u v : E → V) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e)
    (t : E → ℝ) (n : E → ℕ) (e : E) : 0 ≤ mergedDiff u v J t n e := by
  rw [mergedDiff_eq]
  exact mul_nonneg (intensity_nonneg hJ n) (sum_nonneg fun j _ => sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Merge
end
