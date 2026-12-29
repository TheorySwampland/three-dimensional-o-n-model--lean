module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The conditional moment identity bounds a full moment by a product of half powers. The estimate works for both odd and even orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open MeasureTheory

private theorem positive_young (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (x * y * y^k) ≤ y^(k+2) + 2^(k+2) * (Real.sqrt (x^(k+2)) * Real.sqrt (y^(k+2))) := by
  by_cases hl : 2*x ≤ y
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ y*y^k by positivity)]
  refine le_add_of_nonneg_of_le (by positivity) (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow (2^(k+2) : ℝ),mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  have h : y^k ≤ 2^k * x^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hy (le_of_not_ge hl) k
  have h' := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 4 * x^2 * y^(k+2) by positivity)
  have ht := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2^k by
    exact one_le_pow₀ (by norm_num)) (show 0 ≤ 2^k*x^k*(4*x^2*y^(k+2)) by positivity)
  rw [one_mul] at ht
  have hh := h'.trans ht
  simp only [pow_add] at hh ⊢
  linarith only [hh,show 0 ≤ 2^k * (2^k*x^k*(4*x^2*(y^k*y^2))) by positivity]

private theorem mixed_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {p : ℕ} (hx : MemLp X (↑p) μ) :
    MemLp (fun ω => Real.sqrt (|X ω|^p)) 2 μ := by
  have hm : AEStronglyMeasurable (fun ω => Real.sqrt (|X ω|^p)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable (hx.aestronglyMeasurable.norm.pow p)
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [Real.sq_sqrt (pow_nonneg (abs_nonneg _) _)]
  simpa only [Real.norm_eq_abs] using hx.integrable_norm_pow'

theorem young {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {p : ℕ} (hp : 3 ≤ p) (hx : MemLp X (↑p) μ) (hy : MemLp Y (↑p) μ)
    (he : (∫ ω, |Y ω|^p ∂μ) = ∫ ω, X ω * Y ω * |Y ω|^(p-2) ∂μ) :
    (∫ ω, |Y ω|^p ∂μ) ≤ 2^p * ∫ ω, Real.sqrt (|X ω|^p) * Real.sqrt (|Y ω|^p) ∂μ := by
  have hi : Integrable (fun ω => |Y ω|^p) μ := by
    simpa only [Real.norm_eq_abs] using hy.integrable_norm_pow'
  have hj : Integrable (fun ω => Real.sqrt (|X ω|^p) * Real.sqrt (|Y ω|^p)) μ :=
    (mixed_integrable hx).integrable_mul (mixed_integrable hy)
  let v := fun ω => 2 * (X ω * Y ω * |Y ω|^(p-2))
  let u := fun ω => |Y ω|^p + 2^p * (Real.sqrt (|X ω|^p) * Real.sqrt (|Y ω|^p))
  have hu : Integrable u μ := hi.add (hj.const_mul _)
  have hv (ω) : ‖v ω‖ ≤ u ω := by
    dsimp only [u,v]
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2),abs_mul,abs_mul,
      abs_of_nonneg (pow_nonneg (abs_nonneg (Y ω)) (p-2))]
    simpa only [Nat.sub_add_cancel (show 2 ≤ p by omega)] using
      positive_young (p-2) (abs_nonneg (X ω)) (abs_nonneg (Y ω))
  have hi' : Integrable v μ :=
    hu.mono' (aestronglyMeasurable_const.mul
      ((hx.aestronglyMeasurable.mul hy.aestronglyMeasurable).mul
        (hy.aestronglyMeasurable.norm.pow _))) (.of_forall hv)
  have hh := integral_mono hi' hu fun ω => (le_abs_self (v ω)).trans (hv ω)
  dsimp only [u,v] at hh
  rw [integral_const_mul,← he, integral_add hi (hj.const_mul _), integral_const_mul] at hh
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
