module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-!
# A lower bound near a point of nonzero kernel
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open Current.Lattice.Bound (IsLimit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {G : Mixed} {b : Spacing} {f g : RealTest} {i : Fin 3}
    {α : ℕ → Spacing} {c δ s : ℝ} {x₀ y₀ : Point 2}

/-- Triples near the origin and two given points. -/
def near (δ : ℝ) (x₀ y₀ : Point 2) : Set (Config 2 3) :=
  {v | v 0 ∈ Metric.closedBall 0 δ ∧ v 1 ∈ Metric.closedBall x₀ δ ∧ v 2 ∈ Metric.closedBall y₀ δ}

theorem near_compact (δ : ℝ) (x₀ y₀ : Point 2) : IsCompact (near δ x₀ y₀) := by
  let B : Fin 3 → Set (Point 2) :=
    ![Metric.closedBall 0 δ, Metric.closedBall x₀ δ, Metric.closedBall y₀ δ]
  have h : near δ x₀ y₀ = {v : Config 2 3 | ∀ j, v j ∈ B j} := by
    ext v
    simp [near, B, Fin.forall_fin_succ]
  rw [h]
  refine isCompact_pi_infinite fun j => ?_
  fin_cases j <;> exact isCompact_closedBall _ _

theorem cell_location (b : Spacing) (x : Site) : Scaling.Collision.cell b (location b x) = x := by
  funext i
  have hb : b.val ≠ 0 := ne_of_gt b.property
  simp only [Scaling.Collision.cell, location]
  rw [mul_div_cancel_left₀ _ hb, Int.floor_intCast]

theorem mass_sum (b : Spacing) (hf : HasCompactSupport ⇑f) :
    gridMass b f = ∑ x ∈ (location_finite hf b).toFinset, b.val ^ 3 * f (location b x) := by
  refine tsum_eq_sum fun x hx => ?_
  have hn : location b x ∉ tsupport ⇑f := fun hm => hx ((location_finite hf b).mem_toFinset.mpr hm)
  have h₀ : f (location b x) = 0 := image_eq_zero_of_notMem_tsupport hn
  change b.val ^ 3 * f (location b x) = 0
  rw [h₀, mul_zero]

/-- The kernel is approximated uniformly at all lattice triples. -/
theorem skew_uniform (hG : IsLimit ν z α G) (hα : Vanishing α) (i : Fin 3)
    (hi : ∀ v ∈ near δ x₀ y₀, Function.Injective v) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ p x y : Site, ![location (α k) p, location (α k) x, location (α k) y] ∈
      near δ x₀ y₀ → |latticeSkew ν z (α k) i ![p, x, y] -
        skew G i ![location (α k) p, location (α k) x, location (α k) y]| ≤ c := by
  have h (l : Fin 3 → Label) := Metric.tendstoUniformlyOn_iff.mp
    (hG.uniform hα l [] (near_compact δ x₀ y₀) hi) (c / 2) (half_pos hc)
  filter_upwards [h (triple i 0 1), h (triple i 1 0)] with k h₁ h₂ p x y hv
  have he : Scaling.Collision.cell (α k) ∘ ![location (α k) p, location (α k) x, location (α k) y] = ![p, x, y] := by
    funext j
    fin_cases j <;> exact cell_location _ _
  have e₁ := h₁ _ hv
  have e₂ := h₂ _ hv
  simp only [forwardDifferences, partialDerivatives, List.foldr_nil, he, Real.dist_eq] at e₁ e₂
  rw [abs_lt] at e₁ e₂
  rw [latticeSkew, skew, abs_le]
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]

theorem single_lower (hS : IsRawField S) (hG : IsLimit ν z α G) (hα : Vanishing α) (i : Fin 3)
    (hi : ∀ v ∈ near δ x₀ y₀, Function.Injective v) (hc : 0 < c) (hs : |s| = 1)
    (hD : ∀ v ∈ near δ x₀ y₀, c ≤ s * skew G i v)
    (hf : IsUnitBumpAt f x₀ δ) (hg : IsUnitBumpAt g y₀ δ) :
    ∀ᶠ k in atTop, ∀ p : Site, location (α k) p ∈ Metric.closedBall 0 δ →
      c / 2 * (gridMass (α k) f * gridMass (α k) g) ≤ s * single ν S z (α k) f g i p := by
  filter_upwards [skew_uniform hG hα i hi (half_pos hc)] with k hk p hp
  have hf' := hf.hasCompactSupport
  have hg' := hg.hasCompactSupport
  have hb : 0 < (α k).val := (α k).property
  rw [single_expand hS z (α k) hf' hg', mass_sum _ hf', mass_sum _ hg', Finset.sum_mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hx : f (location (α k) x) = 0
  · simp [hx]
  by_cases hy : g (location (α k) y) = 0
  · simp [hy]
  have hv : ![location (α k) p, location (α k) x, location (α k) y] ∈ near δ x₀ y₀ :=
    ⟨hp, hf.support hx, hg.support hy⟩
  have h₁ := hk p x y hv
  have h₂ := hD _ hv
  have h₃ : c / 2 ≤ s * latticeSkew ν z (α k) i ![p, x, y] := by
    have h₄ : |s * (latticeSkew ν z (α k) i ![p, x, y] -
        skew G i ![location (α k) p, location (α k) x, location (α k) y])| ≤ c / 2 := by
      rw [abs_mul, hs, one_mul]
      exact h₁
    have h₅ := (abs_le.mp h₄).1
    rw [mul_sub] at h₅
    linarith
  have hw : 0 ≤ (α k).val ^ 3 * f (location (α k) x) * ((α k).val ^ 3 * g (location (α k) y)) :=
    mul_nonneg (mul_nonneg (by positivity) (hf.nonneg _)) (mul_nonneg (by positivity) (hg.nonneg _))
  have h₆ := mul_le_mul_of_nonneg_left h₃ hw
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
