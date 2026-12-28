module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Shrink
import Mathlib.Tactic

/-! A lower bound from one prescribed first step of a marked path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open Function

variable [DecidableEq I] {x y : I → ℝ}

theorem visit_ge (i : I) {t : ℝ} (hy : y ≤ x) (hi : y i ≤ t * x i) : y ≤ visit i t x := by
  intro k
  by_cases hk : k = i
  · subst k
    simpa [visit] using hi
  simpa [visit, hk] using hy k

theorem sweep_lower {f g : (I → ℝ) → ℝ} (hf : Continuous f) (hg : Cone g)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ y, 0 ≤ y → a * g y ≤ f y)
    (i : I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) (hi : y i ≤ t * x i) :
    ((1 - t) * a * x i ^ 2) * g y ≤ Wick.sweep i f x := by
  have hc := continuous_visit hf i x
  rw [sweep_visit, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t 1)]
  have hu : 0 ≤ ∫ s in 0..t, x i ^ 2 * f (visit i s x) := by
    refine intervalIntegral.integral_nonneg ht fun s hs => ?_
    have hv := visit_nonneg i hs.1 hx
    exact mul_nonneg (sq_nonneg _) ((mul_nonneg ha (hg.nonneg hv)).trans (h _ hv))
  refine le_add_of_nonneg_of_le hu ?_
  have hv : (∫ _s in t..1, x i ^ 2 * (a * g y)) = (1 - t) * a * x i ^ 2 * g y := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← hv]
  refine intervalIntegral.integral_mono_on ht' (intervalIntegrable_const) (hc.intervalIntegrable _ _)
    fun s hs => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left
    (hg.mono hy (visit_ge _ hxy (hi.trans (mul_le_mul_of_nonneg_right hs.1 (hx i))))) ha).trans
      (h _ (visit_nonneg i (ht.trans hs.1) hx))

variable [Fintype I] {A : I → I → ℝ} {c : I → ℝ} {B β : ℝ} {i k j : I}

theorem Data.step (d : Data A c B) (hβ : 0 ≤ β) (e : β ≤ A i k)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hi : y i ≤ t * x i) (j : I) :
    ((1 - t) * β * x i ^ 2) * entry A c k j y ≤ entry A c i j x := by
  rw [entry_eq d.symm i j]
  refine sweep_lower ((continuous_const.mul (continuous_first j)).add
    (continuous_finsetSum _ fun l _ => continuous_const.mul (continuous_entry l j)))
    (entry_cone d.symm d.edge d.source k j) hβ ?_ i ht ht' hx hy hxy hi
  intro z hz
  have h₀ (l) := entry_nonneg d.symm d.edge d.source l j z
  exact le_add_of_nonneg_of_le (mul_nonneg (d.source i)
    (first_nonneg d.symm d.edge d.source j z))
    ((mul_le_mul_of_nonneg_right e (h₀ k)).trans
      (Finset.single_le_sum (f := fun l => A i l * entry A c l j z)
        (fun l _ => mul_nonneg (d.edge i l) (h₀ l)) (Finset.mem_univ k)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
