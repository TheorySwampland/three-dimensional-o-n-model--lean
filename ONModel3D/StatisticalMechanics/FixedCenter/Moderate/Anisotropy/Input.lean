module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Block averages on the dyadic torus as edge sums, critical-state/work/moderate.md,
section three, item 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub mean_const_mul)


/-- The difference of a function on the torus and its average with the kernel `K`. -/
def gap {T : Type} [Fintype T] (K : T → T → ℝ) (f : T → ℝ) (x : T) : ℝ := f x - ∑ y, K x y * f y

/-- The sum of the differences of `f` across the edges with the weights `g`. -/
def across {k : ℕ} (g : DyadicTorus k × Fin 3 → ℝ) (f : DyadicTorus k → ℝ) : ℝ :=
  ∑ e, g e * (f e.1 - f (Large.target (dyadicProjection k) e))

/-- Averages at the scale `2^i`. The distance to the average costs the square of the scale,
and the distance of the average to the full mean costs its inverse. -/
def BlockBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ k i : ℕ, i ≤ k + 2 →
  ∃ K : DyadicTorus k → DyadicTorus k → ℝ,
    (∀ w : DyadicTorus k → ℝ, ∃ g : DyadicTorus k × Fin 3 → ℝ,
      (∀ f, ∑ x, w x * gap K f x = across g f) ∧ ∑ e, g e ^ 2 ≤ C * 4 ^ i * ∑ x, w x ^ 2) ∧
    ∀ x, ∃ g : DyadicTorus k × Fin 3 → ℝ,
      (∀ f, ∑ y, K x y * f y - (∑ y, f y) / Fintype.card (DyadicTorus k) = across g f) ∧
      ∑ e, g e ^ 2 ≤ C / 2 ^ i

section Mean

variable {N : ℕ+} {I J : Type} [Fintype I] {H : (I → Spin N) → ℝ}

theorem mean_combination (hH : Continuous H) (S : Finset J) (c : J → ℝ)
    {F : J → (I → Spin N) → ℝ} (hF : ∀ j, Continuous (F j)) :
    mean H (fun σ => ∑ j ∈ S, c j * F j σ) = ∑ j ∈ S, c j * mean H (F j) := by
  have hi (j : J) : Integrable (fun σ => c j * F j σ * Real.exp (H σ)) (prior I N) :=
    (((hF j).const_mul _).mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [mean, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hi j, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_assoc, integral_const_mul, mul_div_assoc]

variable {T : Type} [Fintype T]

omit [Fintype I] in
theorem continuous_gap (K : T → T → ℝ) {F : T → (I → Spin N) → ℝ} (hF : ∀ x, Continuous (F x))
    (x : T) : Continuous fun σ => gap K (fun y => F y σ) x :=
  (hF x).sub (continuous_finsetSum _ fun y _ => (hF y).const_mul _)

theorem mean_gap (hH : Continuous H) (K : T → T → ℝ) {F : T → (I → Spin N) → ℝ}
    (hF : ∀ x, Continuous (F x)) (x : T) :
    mean H (fun σ => gap K (fun y => F y σ) x) = gap K (fun y => mean H (F y)) x := by
  have hc : Continuous fun σ => ∑ y, K x y * F y σ :=
    continuous_finsetSum _ fun y _ => (hF y).const_mul _
  rw [gap, ← mean_combination hH Finset.univ (K x) hF]
  exact mean_sub H (hF x) hc hH

end Mean

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
