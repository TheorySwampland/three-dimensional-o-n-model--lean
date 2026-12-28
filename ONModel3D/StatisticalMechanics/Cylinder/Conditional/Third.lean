module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Local
import Mathlib.Tactic

/-! Three local functions are controlled by any of their three cuts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open Sign (action)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {A B E : ℝ}
  {X Y Z : (I → ℤˣ) → ℝ} {s t u : Finset I} {β : ℝ}

theorem link_union (H : (I → Spin N) → ℝ) (σ : I → Spin N) (s t u : Finset I) :
    link H σ (s ∪ t) u ≤ link H σ s u + link H σ t u := by
  have he : link H σ (s ∪ t) u + link H σ (s ∩ t) u = link H σ s u + link H σ t u :=
    sum_union_inter
  exact (le_add_of_nonneg_right (link_nonneg H σ _ _)).trans_eq he

theorem third_abs (H : (I → Spin N) → ℝ) (σ : I → Spin N) (hx : Local X s A)
    (hy : Local Y t B) (hz : Local Z u E) : |third H σ X Y Z| ≤ 6 * (A * B * E) := by
  have hxy := cov_abs H σ (hx.mul hy).bound hz.bound
  have hx' := mul_le_mul (mean_abs H σ hx.bound) (cov_abs H σ hy.bound hz.bound)
    (abs_nonneg _) hx.nonneg
  have hy' := mul_le_mul (mean_abs H σ hy.bound) (cov_abs H σ hx.bound hz.bound)
    (abs_nonneg _) hy.nonneg
  rw [third]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  exact (add_le_add (add_le_add hxy hx') hy').trans_eq (by ring)

theorem third_cut [AddCommGroup I] (hβ : 0 ≤ β) (p : Site →+ I) (h : ℝ) (σ : I → Spin N)
    (hx : Local X s A) (hy : Local Y t B) (hz : Local Z u E) :
    |third (action β p h) σ X Y Z| ≤ 2 * (A * B * E) *
      (link (action β p h) σ s u + link (action β p h) σ t u) := by
  let H := action (N := N) β p h
  have hxy := ((hx.mul hy).cov_le hz hβ p h σ).trans
    (mul_le_mul_of_nonneg_left (link_union H σ s t u)
      (mul_nonneg (mul_nonneg hx.nonneg hy.nonneg) hz.nonneg))
  have hx' := mul_le_mul (mean_abs H σ hx.bound) (hy.cov_le hz hβ p h σ)
    (abs_nonneg _) hx.nonneg
  have hy' := mul_le_mul (mean_abs H σ hy.bound) (hx.cov_le hz hβ p h σ)
    (abs_nonneg _) hy.nonneg
  rw [third]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  exact (add_le_add (add_le_add hxy hx') hy').trans_eq (by dsimp only [H]; ring)

theorem continuous_third {H : (I → Spin N) → ℝ}
    {X Y Z : (I → Spin N) → (I → ℤˣ) → ℝ}
    (hH : Continuous H) (hX : ∀ ε, Continuous fun σ => X σ ε)
    (hY : ∀ ε, Continuous fun σ => Y σ ε) (hZ : ∀ ε, Continuous fun σ => Z σ ε) :
    Continuous fun σ => third H σ (X σ) (Y σ) (Z σ) :=
  ((continuous_cov (X := fun σ ε => X σ ε * Y σ ε) hH
    (fun ε => (hX ε).mul (hY ε)) hZ).sub
    ((continuous_mean hH hX).mul (continuous_cov hH hY hZ))).sub
    ((continuous_mean hH hY).mul (continuous_cov hH hX hZ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
