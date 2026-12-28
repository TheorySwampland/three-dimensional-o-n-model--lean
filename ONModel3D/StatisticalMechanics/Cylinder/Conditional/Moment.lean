module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Third
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Quartic
import Mathlib.Tactic

/-! Fourth-moment bookkeeping for continuous functions on a compact probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [CompactSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℝ} {X Y : Ω → ℝ}


structure Bound (μ : Measure Ω) (X : Ω → ℝ) (A : ℝ) : Prop where
  continuous : Continuous X
  norm : lpNorm X 4 μ ≤ A

namespace Bound

omit [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem nonneg (hx : Bound μ X A) : 0 ≤ A := lpNorm_nonneg.trans hx.norm

omit [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem mono (hx : Bound μ X A) (h : A ≤ B) : Bound μ X B :=
  ⟨hx.continuous, hx.norm.trans h⟩

omit [CompactSpace Ω] [IsProbabilityMeasure μ] in
theorem integral (hx : Bound μ X A) : (∫ x, X x ^ 4 ∂μ) ≤ A ^ 4 := by
  rw [← Blocks.fourth μ hx.continuous]
  exact pow_le_pow_left₀ lpNorm_nonneg hx.norm _

omit [CompactSpace Ω] [IsProbabilityMeasure μ] in
theorem of_integral (hx : Continuous X) (ha : 0 ≤ A)
    (h : (∫ x, X x ^ 4 ∂μ) ≤ A ^ 4) : Bound μ X A :=
  ⟨hx, Blocks.fourth_le hx ha h⟩

theorem of_abs (μ : Measure Ω) [IsProbabilityMeasure μ] (hx : Continuous X) (ha : 0 ≤ A)
    (h : ∀ x, |X x| ≤ A) : Bound μ X A := by
  refine of_integral hx ha ?_
  have hc := (hx.pow 4).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  refine (integral_mono hc (integrable_const (A^4)) fun x => ?_).trans_eq (by simp)
  simpa only [Pi.pow_apply, Even.pow_abs (by decide : Even 4)] using
    pow_le_pow_left₀ (abs_nonneg _) (h x) 4

theorem add (hx : Bound μ X A) (hy : Bound μ Y B) : Bound μ (fun x => X x + Y x) (A + B) :=
  ⟨hx.continuous.add hy.continuous,
    (Blocks.fourth_add μ hx.continuous Y).trans (add_le_add hx.norm hy.norm)⟩

theorem sub (hx : Bound μ X A) (hy : Bound μ Y B) : Bound μ (fun x => X x - Y x) (A + B) :=
  ⟨hx.continuous.sub hy.continuous,
    (lpNorm_sub_le (g := Y)
      (hx.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)) (by norm_num)).trans
      (add_le_add hx.norm hy.norm)⟩

omit [CompactSpace Ω] [IsProbabilityMeasure μ] in
theorem absolute (hx : Bound μ X A) : Bound μ (fun x => |X x|) A :=
  ⟨hx.continuous.abs, (lpNorm_fun_abs hx.continuous.measurable.aestronglyMeasurable 4).trans_le hx.norm⟩

theorem dominate (hy : Bound μ Y B) (hx : Continuous X) (h : ∀ x, |X x| ≤ |Y x|) :
    Bound μ X B :=
  ⟨hx, (lpNorm_mono_real (g := fun x => |Y x|)
    (hy.continuous.abs.memLp_of_hasCompactSupport (.of_compactSpace _))
    (fun x => by rw [Real.norm_eq_abs]; exact h x)).trans hy.absolute.norm⟩

theorem mul (hy : Bound μ Y B) (hx : Continuous X) (ha : 0 ≤ A) (h : ∀ x, |X x| ≤ A) :
    Bound μ (fun x => X x * Y x) (A * B) := by
  have hd : Bound μ (A • Y) (A * B) := by
    refine ⟨continuous_const.mul hy.continuous, ?_⟩
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hy.norm ha
  apply hd.dominate (hx.mul hy.continuous)
  intro x
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

theorem sum {κ : Type} {s : Finset κ} {a : κ → ℝ} {f : κ → Ω → ℝ}
    (h : ∀ i ∈ s, Bound μ (f i) (a i)) :
    Bound μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, a i) :=
  ⟨continuous_finsetSum _ fun i hi => (h i hi).continuous,
    (Blocks.fourth_sum μ f fun i hi => (h i hi).continuous).trans
      (sum_le_sum fun i hi => (h i hi).norm)⟩

omit [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsProbabilityMeasure μ] in
theorem div_nat (hx : Bound μ X A) {n : ℕ} (hn : 0 < n) :
    Bound μ (fun x => X x / n) (A / n) :=
  ⟨hx.continuous.div_const _, (lpNorm_fun_div_natCast hn.ne' X 4 μ).trans_le
    (div_le_div_of_nonneg_right hx.norm (by positivity))⟩

theorem of_cut (hx : Continuous X) (hy : Continuous Y) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h1 : ∀ x, |X x| ≤ A) (h2 : ∀ x, |X x| ≤ A * Y x)
    (he : (∫ x, Y x ∂μ) ≤ B ^ 4) :
    Bound μ X (A * B) := by
  refine of_integral hx (mul_nonneg ha hb) ?_
  have hi := (hx.pow 4).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hj := hy.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  refine (integral_mono hi (hj.const_mul (A^4)) fun x => ?_).trans ?_
  · calc
      X x ^ 4 = |X x| ^ 3 * |X x| := by
        rw [← pow_succ, Even.pow_abs (by decide : Even 4)]
      _ ≤ A ^ 3 * (A * Y x) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h1 x) _)
          (h2 x) (abs_nonneg _) (pow_nonneg ha _)
      _ = _ := by ring
  · rw [integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left he (pow_nonneg ha _)

end Bound

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
