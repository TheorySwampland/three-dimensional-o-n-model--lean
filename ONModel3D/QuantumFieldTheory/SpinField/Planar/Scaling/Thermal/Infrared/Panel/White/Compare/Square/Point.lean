module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Square.Scalar
import Mathlib.Tactic.Linarith

/-! A weak mixed density already incurs root loss. A strong mixed density
allows the negative quadratic term to absorb the prediction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare

open MeasureTheory
open scoped Real

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {g p q : X → ℝ} {A : ℝ}

theorem masked {v : X → ℝ} (hv : Measurable v) {M : ℝ} (hm : ∀ x, |v x| ≤ M)
    (hp : Continuous p) : Integrable (fun x => v x * p x) μ :=
  (hp.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
    hv.aestronglyMeasurable (c := M) (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hm x)

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem square_bound (hg : ∀ x, |g x| ≤ 2) (x : X) : |g x ^ 2| ≤ 4 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) (hg x) 2).trans_eq (by norm_num)

omit [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem score_bound {u : ℝ} (hg : ∀ x, |g x| ≤ 2) (hu : |u| ≤ 2) (x : X) :
    |2*g x*u - u^2| ≤ 12 := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hg x) zero_le_two)
    hu (abs_nonneg _) (by norm_num)) (pow_le_pow_left₀ (abs_nonneg _) hu 2)).trans_eq (by norm_num)

private theorem compact_int {v : X → ℝ} (hv : Continuous v) : Integrable v μ :=
  hv.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem point (hp : Continuous p) (hq : Continuous q) (hn : ∀ x, 0 ≤ p x)
    (hl : ∀ x, 1/2 ≤ q x) (hh : ∀ x, q x ≤ 3/2)
    (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2) (u : ℝ) (hu : |u| ≤ 2)
    (hA : |∫ x, g x * q x ∂μ| ≤ A) :
    (∫ x, (2*g x*u-u^2)*p x ∂μ) ≤
      64*A^2 + 64*(∫ x, g x^2 * (√(p x) - √(q x))^2 ∂μ) +
        32*(∫ x, g x^2 ∂μ) * (∫ x, (√(p x) - √(q x))^2 ∂μ) := by
  let d := fun x => (√(p x)-√(q x))^2
  have hd : Continuous d := (hp.sqrt.sub hq.sqrt).pow 2
  have hi : Integrable (fun x => (2*g x*u-u^2)*p x) μ :=
    masked ((measurable_const.mul hg |>.mul measurable_const).sub measurable_const)
      (score_bound hg' hu) hp
  have hw : Integrable (fun x => g x^2 * d x) μ :=
    masked (hg.pow_const 2) (square_bound hg') hd
  have hv : Integrable (fun x => g x^2) μ := by
    simpa only [mul_one] using
      (masked (μ := μ) (hg.pow_const 2) (square_bound hg') (continuous_const (y := (1:ℝ))))
  have hw₀ : 0 ≤ ∫ x, g x^2 * d x ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv₀ : 0 ≤ ∫ x, g x^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rcases le_total (∫ x, p x ∂μ) (1/8) with h|h
  · have hm : (∫ _ : X, (1/2:ℝ) ∂μ) ≤ ∫ x, 2 * d x + 2 * p x ∂μ := by
      refine integral_mono (integrable_const _) ((compact_int hd).const_mul _ |>.add
        ((compact_int hp).const_mul _)) (fun x => ?_)
      exact (hl x).trans (roots (hn x) (by linarith only [hl x]))
    rw [integral_add ((compact_int hd).const_mul _) ((compact_int hp).const_mul _),
      integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hm
    have ht : 1/8 ≤ ∫ x, d x ∂μ := by linarith only [h,hm]
    have he := integral_mono hi ((hw.const_mul 2).add (hv.const_mul 3))
      (fun x => small_density (hn x) (hl x) (hh x) (g x) u)
    rw [integral_add' (hw.const_mul 2) (hv.const_mul 3)] at he
    simp only [integral_const_mul] at he
    change _ ≤ 64*A^2 + 64*(∫ x, g x^2 * d x ∂μ) + 32*(∫ x, g x^2 ∂μ)*(∫ x, d x ∂μ)
    linarith only [he,hw₀,hv₀,mul_le_mul_of_nonneg_left ht hv₀,sq_nonneg A]
  have hj : Integrable (fun x => g x * q x) μ := masked hg hg' hq
  have hk := (integrable_const (3*u^2/64)).sub ((compact_int (μ := μ) hp).const_mul (u^2/2))
  have he := integral_mono hi (((hj.const_mul (2*u)).add hk).add (hw.const_mul 64))
    (fun x => large_density (hn x) (hl x) (hh x) (g x) u)
  rw [integral_add' ((hj.const_mul (2*u)).add hk) (hw.const_mul 64),
    integral_add' (hj.const_mul _) hk,integral_sub' (integrable_const _) ((compact_int hp).const_mul _)]
    at he
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul] at he
  have ht := sq_le_sq.mpr (hA.trans (le_abs_self A))
  change _ ≤ 64*A^2 + 64*(∫ x, g x^2 * d x ∂μ) + 32*(∫ x, g x^2 ∂μ)*(∫ x, d x ∂μ)
  linarith only [he,ht,mul_le_mul_of_nonneg_left h (sq_nonneg u),
    sq_nonneg (8*(∫ x, g x*q x ∂μ) - u/8), mul_nonneg hv₀
      (integral_nonneg (μ := μ) (f := d) fun _ => sq_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare
end
