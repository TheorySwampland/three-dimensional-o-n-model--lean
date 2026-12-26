module

public import ONModel3D.StatisticalMechanics.Cylinder.Hellinger.Upper
import Mathlib.Tactic

/-! Apply the upper bound both to a test and to the difference between
its ceiling and the test. The total deficit then controls the negative
part of the weighted comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger

open Filter MeasureTheory Real
open scoped Topology BoundedContinuousFunction

variable {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → Y}
  {u v u' v' : ∀ n, Ω n → ℝ} {ν : Measure Y} {a b a' b' : Y → ℝ} {K q M δ ε : ℝ}

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {z : Z → Y}
    {s t : Z → ℝ} {f : Y →ᵇ ℝ} {A : ℝ}

theorem complement (f : Y →ᵇ ℝ) (A : ℝ) (hz : Measurable z)
    (hs : MemLp s 2 ρ) (ht : MemLp t 2 ρ) :
    weight ρ z s t (BoundedContinuousFunction.const Y A - f) =
      A * (∫ x, s x * t x ∂ρ) - weight ρ z s t f := by
  have hi := pair_int hs ht
  simp only [weight, sub_apply, BoundedContinuousFunction.const_apply, sub_mul]
  rw [integral_sub (hi.const_mul A) (test_int f hz hi), integral_const_mul]

theorem Read.deficit (r : Read μ X u v ν a b q) (r' : Read μ X u' v' ν a' b' q)
    (h : Density ν a b K) (h' : Density ν a' b' K)
    (hX : ∀ᶠ n in atTop, Measurable (X n)) (hf : ∀ y, 0 ≤ f y)
    (hp : 0 < A) (hA : ∀ y, f y ≤ A) (hδ : 0 ≤ δ)
    (hd : ∀ᶠ n in atTop,
      (∫ y, b y * b' y ∂ν) - (∫ x, v n x * v' n x ∂μ n) ≤ δ) (he : 0 < ε) :
    ∀ᶠ n in atTop, |weight (μ n) (X n) (v n) (v' n) f - weight ν id b b' f| ≤ ε + A * δ := by
  let F := BoundedContinuousFunction.const Y A - f
  have hF (y : Y) : 0 ≤ F y := sub_nonneg.mpr (hA y)
  have hFA (y : Y) : F y ≤ A := sub_le_self A (hf y)
  filter_upwards [r.upper r' h h' hX hf hp hA he, r.upper r' h h' hX hF hp hFA he,
    r.eventually, r'.eventually, hX, hd] with n hu hl hv hv' hx hn
  refine abs_le.mpr ⟨?_, ?_⟩
  · unfold F at hl
    rw [complement f A hx hv.2.1 hv'.2.1, complement f A measurable_id h.mem_b h'.mem_b] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left hn hp.le]
  exact (sub_le_iff_le_add'.mpr hu).trans (le_add_of_nonneg_right (mul_nonneg hp.le hδ))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Hellinger
end
