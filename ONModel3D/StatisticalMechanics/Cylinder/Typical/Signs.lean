module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Translate
import Mathlib.Tactic

/-! Adding an absolute value to a Gaussian generating function costs at most one binary choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

namespace Sample

variable {T X : Type} [Fintype T] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [CompactSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {D : T → X → ℝ} {G : X → ℝ} {c t : ℝ} {n : ℕ} {f w : T → ℝ}

def test (D : T → X → ℝ) (g : T → ℝ) (σ : X) := ∑ i, g i * D i σ

omit [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X] in
theorem continuous_test (hD : ∀ i, Continuous (D i)) (g : T → ℝ) :
    Continuous (test D g) :=
  continuous_finsetSum _ fun i _ => (hD i).const_mul _

def Bound (μ : Measure X) (D : T → X → ℝ) (c : ℝ) (n : ℕ) (f : T → ℝ) (G : X → ℝ) : Prop :=
  ∀ g : T → ℝ, (∫ σ, Real.exp (G σ + test D g σ) ∂μ) ≤
    Real.exp (n + c * ∑ i, (f i + |g i|)^2)

omit [TopologicalSpace X] [OpensMeasurableSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
theorem with_sign (h : Bound μ D c n f G) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, 0 ≤ w i) {r : ℝ} (hr : |r| = t) (g : T → ℝ) :
    (∫ σ, Real.exp (G σ + r * test D w σ + test D g σ) ∂μ) ≤
      Real.exp (n + c * ∑ i, (f i + t * w i + |g i|)^2) := by
  have he (σ : X) :
      G σ + r * test D w σ + test D g σ = G σ + test D (fun i => r * w i + g i) σ := by
    simp only [test, mul_sum, add_mul, sum_add_distrib, mul_assoc, add_assoc]
  simp only [he]
  refine (h _).trans (Real.exp_le_exp.mpr (by
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) hc)
    apply pow_le_pow_left₀ (add_nonneg (hf i) (abs_nonneg _))
    rw [add_assoc]
    exact add_le_add le_rfl ((abs_add_le _ _).trans_eq (by rw [abs_mul, hr, abs_of_nonneg (hw i)]))))

theorem absolute (h : Bound μ D c n f G) (hc : 0 ≤ c) (hf : ∀ i, 0 ≤ f i)
    (hw : ∀ i, 0 ≤ w i) (ht : 0 ≤ t) (hD : ∀ i, Continuous (D i)) (hG : Continuous G) :
    Bound μ D c (n+1) (fun i => f i + t * w i) (fun σ => G σ + t * |test D w σ|) := by
  intro g
  have hi (r : ℝ) : Integrable
      (fun σ => Real.exp (G σ + r * test D w σ + test D g σ)) μ :=
    ((hG.add ((continuous_test hD w).const_mul r)).add (continuous_test hD g)).rexp
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  apply le_trans (b := (∫ σ, Real.exp (G σ + t * test D w σ + test D g σ) +
    Real.exp (G σ + -t * test D w σ + test D g σ) ∂μ))
  · refine integral_mono_of_nonneg (.of_forall fun _ => (Real.exp_pos _).le)
      ((hi t).add (hi (-t))) (.of_forall fun σ => ?_)
    dsimp only
    rcases le_total 0 (test D w σ) with h' | h'
    · rw [abs_of_nonneg h']
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h', mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  rw [integral_add (hi t) (hi (-t))]
  refine (add_le_add (with_sign h hc hf hw (abs_of_nonneg ht) g)
    (with_sign h hc hf hw ((abs_neg t).trans (abs_of_nonneg ht)) g)).trans ?_
  rw [← two_mul, Nat.cast_add, Nat.cast_one, add_comm (n : ℝ) 1, add_assoc, Real.exp_add 1]
  exact mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) (Real.exp_pos _).le

end Sample


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
