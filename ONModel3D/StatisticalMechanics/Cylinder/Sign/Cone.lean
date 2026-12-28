module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Ghost
import Mathlib.Tactic

/-! Positive amplitude series and the geometric midpoint inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

/-- The middle member of a geometric progression of amplitudes. -/
structure Middle (x y z : I → ℝ) : Prop where
  left : 0 ≤ x
  mid : 0 ≤ y
  right : 0 ≤ z
  sq : ∀ i, y i ^ 2 = x i * z i

/-- A quadratic-form version of the geometric midpoint inequality. -/
def Triple (a b c : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * u * v * b ≤ u ^ 2 * a + v ^ 2 * c

theorem Triple.mul {a b c s : ℝ} (h : Triple a b c) (hs : 0 ≤ s) :
    Triple (s * a) (s * b) (s * c) := by
  intro u v hu hv
  linarith only [mul_le_mul_of_nonneg_left (h u v hu hv) hs]

theorem Triple.sum {κ : Type} (s : Finset κ) {f g h : κ → ℝ}
    (hT : ∀ k ∈ s, Triple (f k) (g k) (h k)) :
    Triple (∑ k ∈ s, f k) (∑ k ∈ s, g k) (∑ k ∈ s, h k) := by
  intro u v hu hv
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k hk => hT k hk u v hu hv

theorem Triple.tsum {f g h : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (hh : Summable h)
    (hT : ∀ k, Triple (f k) (g k) (h k)) :
    Triple (∑' k, f k) (∑' k, g k) (∑' k, h k) := by
  intro u v hu hv
  exact le_of_tendsto_of_tendsto' (hg.hasSum.const_mul _)
    ((hf.hasSum.const_mul _).add (hh.hasSum.const_mul _)) fun s =>
      Triple.sum s (fun i _ => hT i) u v hu hv

theorem Triple.interval {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hT : ∀ t ∈ Set.Icc (0:ℝ) 1, Triple (f t) (g t) (h t)) :
    Triple (∫ t in (0:ℝ)..1, f t) (∫ t in (0:ℝ)..1, g t) (∫ t in (0:ℝ)..1, h t) := by
  intro u v hu hv
  have hF : Continuous fun t => u ^ 2 * f t := continuous_const.mul hf
  have hG : Continuous fun t => 2 * u * v * g t := continuous_const.mul hg
  have hH : Continuous fun t => v ^ 2 * h t := continuous_const.mul hh
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hF.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
  exact intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
    ((hF.add hH).intervalIntegrable _ _) fun t ht => hT t ht u v hu hv

/-- Properties of the positive amplitude series used in a field path. -/
structure Cone (f : (I → ℝ) → ℝ) : Prop where
  continuous : Continuous f
  nonneg : ∀ {x}, 0 ≤ x → 0 ≤ f x
  mono : ∀ {x y}, 0 ≤ x → x ≤ y → f x ≤ f y
  middle : ∀ {x y z}, Middle x y z → Triple (f x) (f y) (f z)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
