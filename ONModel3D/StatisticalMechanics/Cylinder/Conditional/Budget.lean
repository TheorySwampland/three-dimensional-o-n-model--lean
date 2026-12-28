module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Moment
import Mathlib.Tactic

/-! Turn a summable posterior two-point tail into deterministic costs for any two finite supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
variable {I : Type} {N : ℕ+} {K : ℝ}

def rect (a : I → I → ℝ) (s t : Finset I) := ∑ i ∈ s, ∑ j ∈ t, a i j

theorem sum_eighth {s : Finset I} {f : I → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 8) ≤ (∑ i ∈ s, f i)^8 := by
  rw [pow_succ (∑ i ∈ s, f i), mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf i hi) (single_le_sum hf hi) 7) (hf i hi)

theorem sum_fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 4 + y ^ 4 ≤ (x + y) ^ 4 := by
  have h := mul_nonneg (mul_nonneg hx hy) (add_nonneg
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg x))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (mul_nonneg hx hy)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg y)))
  linarith only [h]

variable [Fintype I] [DecidableEq I] {H : (I → Spin N) → ℝ} {μ : Measure (I → Spin N)}
    {a : I → I → ℝ}

structure Budget (μ : Measure (I → Spin N)) (H : (I → Spin N) → ℝ)
    (K : ℝ) (a : I → I → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  row : ∀ i, ∑ j, a i j ≤ K
  symm : ∀ i j, a i j = a j i
  cost : ∀ i j, (∫ σ, |corr H σ i j| ∂μ) ≤ a i j ^ 8

theorem Tail.budget (ht : Tail μ H K) : ∃ a, Budget μ H K a := by
  obtain ⟨a,ha,hr,he⟩ := ht
  refine ⟨fun i j => min (a i j) (a j i), fun i j => le_min (ha i j) (ha j i),
    fun i => (sum_le_sum fun j _ => min_le_left _ _).trans (hr i), fun i j => min_comm _ _,
    fun i j => ?_⟩
  rcases le_total (a i j) (a j i) with hij | hji
  · rw [min_eq_left hij]
    exact he i j
  · rw [min_eq_right hji]
    simp_rw [corr_comm H _ i j]
    exact he j i

theorem Budget.K_nonneg [Nonempty I] (ha : Budget μ H K a) : 0 ≤ K := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (sum_nonneg fun j _ => ha.nonneg i j).trans (ha.row i)

theorem Budget.rect_nonneg (ha : Budget μ H K a) (s t : Finset I) :
    0 ≤ rect a s t := sum_nonneg fun i _ => sum_nonneg fun j _ => ha.nonneg i j

theorem Budget.rect_comm (ha : Budget μ H K a) (s t : Finset I) :
    rect a s t = rect a t s := by
  rw [rect, rect, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ha.symm _ _

theorem Budget.rect_union (ha : Budget μ H K a) (s t u : Finset I) :
    rect a (s ∪ t) u ≤ rect a s u + rect a t u := by
  have he : rect a (s ∪ t) u + rect a (s ∩ t) u = rect a s u + rect a t u := sum_union_inter
  exact (le_add_of_nonneg_right (ha.rect_nonneg _ _)).trans_eq he

theorem continuous_link (hH : Continuous H) (s t : Finset I) :
    Continuous fun σ => link H σ s t :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_corr hH i j).abs

theorem Budget.integral_link [IsFiniteMeasure μ] (ha : Budget μ H K a)
    (hH : Continuous H) (s t : Finset I) : (∫ σ, link H σ s t ∂μ) ≤ (rect a s t)^8 := by
  have hi (i j : I) := ((continuous_corr hH i j).abs).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  rw [show (fun σ => link H σ s t) = fun σ => ∑ i ∈ s, ∑ j ∈ t, |corr H σ i j| from rfl,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine le_trans ?_ (sum_eighth (s := s) (f := fun i => ∑ j ∈ t, a i j)
    fun i _ => sum_nonneg fun j _ => ha.nonneg i j)
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  exact (sum_le_sum fun j _ => ha.cost i j).trans (sum_eighth fun j _ => ha.nonneg i j)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
