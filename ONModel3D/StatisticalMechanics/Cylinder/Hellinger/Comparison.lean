module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Weight
public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Ratio
import Mathlib.Tactic

/-! Comparison before taking limits. The two physical square tests
majorize the weighted affinity, and each limiting test differs from the
model affinity by at most the regularizer times the test bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {z : Z → Y} {s t : Z → ℝ}
  {f : Y →ᵇ ℝ} {τ A : ℝ}

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] in
theorem weight_comm (ρ : Measure Z) (z : Z → Y) (s t : Z → ℝ) (f : Y →ᵇ ℝ) :
    weight ρ z s t f = weight ρ z t s f := by
  simp only [weight, mul_comm (s _) (t _)]

theorem Density.pair_integral (h : Density ν a b K) (h' : Density ν a' b' K)
    (hτ : 0 < τ) (hf : ∀ y, 0 ≤ f y) (hz : Measurable z) (hs : MemLp s 2 ρ) (ht : MemLp t 2 ρ) :
    2 * weight ρ z s t f ≤
      (∫ x, (f * h.ratio h' hτ) (z x) * s x ^ 2 ∂ρ) +
        ∫ x, (f * h'.ratio h hτ) (z x) * t x ^ 2 ∂ρ := by
  have hi := test_int (f * h.ratio h' hτ) hz hs.integrable_sq
  have hj := test_int (f * h'.ratio h hτ) hz ht.integrable_sq
  rw [weight, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono ((test_int f hz (pair_int hs ht)).const_mul 2) (hi.add hj) ?_
  intro x
  simp only [mul_apply, mul_assoc]
  rw [mul_left_comm (2:ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (h.pair_le h' hτ _ _ _) (hf _)

theorem Density.model_integral (h : Density ν a b K) (h' : Density ν a' b' K)
    (hτ : 0 < τ) (hf : ∀ y, 0 ≤ f y) (hA : ∀ y, f y ≤ A) :
    (∫ y, (f * h.ratio h' hτ) y * b y ^ 2 ∂ν) ≤ weight ν id b b' f + τ * A := by
  have hi : Integrable (fun y => (f * h.ratio h' hτ) y * b y ^ 2) ν :=
    test_int _ measurable_id h.mem_b.integrable_sq
  have hj : Integrable (fun y => f y * (b y * b' y)) ν :=
    test_int _ measurable_id (pair_int h.mem_b h'.mem_b)
  have hl := h.mem_b.integrable_sq.const_mul (τ * A)
  refine (integral_mono hi (hj.add hl) ?_).trans_eq ?_
  · intro y
    simp only [Pi.add_apply]
    rw [mul_apply, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (h.model_le h' hτ y) (hf y)).trans ?_
    rw [mul_add, mul_left_comm (f y) τ, mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hA y) (sq_nonneg _)) hτ.le) _
  simp only [Pi.add_apply]
  rw [integral_add hj hl, integral_const_mul, h.nb, mul_one]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
