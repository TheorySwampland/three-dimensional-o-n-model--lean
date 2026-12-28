module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Site
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Growth

/-! A positive spin moment controls the total variation of signed
sampling weights. Its component labels may be chosen independently
of the observable. No separation or sign is required of the tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Observation.Lattice (term value)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ}

theorem mass_bound (hν : IsFreeBoundaryState betaChi ν) (f : Fin n → RealTest) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a : Spacing) (l : Fin n → Fin 2), ∑' x, |term ν a l f x| ≤ B := by
  have hi := Mesh.input_of_free hν
  obtain ⟨T, -, ht⟩ := OrderedPhase.Flat.exists_continuous_tensor n
  let K := growthConstant * (n.factorial : ℝ) ^ 2
  let c := growthSeminorm (n * 4) (T f)
  have hc : 0 ≤ c := growth_nonneg _ _
  refine ⟨K * c, mul_nonneg (mul_nonneg growthConstant_pos.le (sq_nonneg _)) hc, fun a l => ?_⟩
  have he (x : Fin n → Site) : |term ν a l f x| =
      jointWeight ν a l x * ‖T f (jointPoint a x)‖ := by
    have hx : term ν a l f x = jointWeight ν a l x * ∏ j, f j (jointPoint a x j) := by
      simp only [term, sampleCoeff, jointWeight, jointPoint, Finset.prod_mul_distrib, Fin.prod_const]
      ring
    rw [hx, abs_mul, abs_of_nonneg (hi.positive.jointWeight_nonneg a l x), ht,
      Complex.norm_real, Real.norm_eq_abs]
  apply le_of_tendsto ((summable_term l f ν a).abs.hasSum.comp (tupleBox_tendsto n))
  filter_upwards with r
  have hb := (weighted_product_eq_joint ν a (box r) l (fun _ => decay)).symm.trans_le
    (hi.pressure.integral_decay_product_le hi.reflected.stationary
      hi.positive.twoPoint_nonneg a (box r) l)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hc)
  simp only [Function.comp_apply, Finset.sum_map, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  let x := tupleEmbedding n (box r) z
  rw [he]
  exact (mul_le_mul_of_nonneg_left (weighted_joint_le (T f) (jointPoint a x))
    (hi.positive.jointWeight_nonneg a l x)).trans_eq
      ((mul_left_comm _ _ _).trans ((mul_comm _ _).trans (by rfl)))

/-- A local insertion with a common scalar part can be summed against
the full word. Only sites carrying nonzero sampling weight are used. -/
theorem centered_sum (hν : IsFreeBoundaryState betaChi ν) (a : Spacing)
    (l m : Fin n → Fin 2) (f : Fin n → RealTest) (X : (Fin n → Site) → ℝ)
    {D d : ℝ} (h : ∀ x, weight ν a f x ≠ 0 →
      |X x - d * spinMoment ν l x| ≤ D * spinMoment ν m x) :
    Summable (fun x => weight ν a f x * X x) ∧
    |(∑' x, weight ν a f x * X x) - d * value ν a l f| ≤ D * ∑' x, |term ν a m f x| := by
  let g x := weight ν a f x * X x - d * term ν a l f x
  have hg (x) : ‖g x‖ ≤ D * |term ν a m f x| := by
    change ‖weight ν a f x * X x - d * (weight ν a f x * spinMoment ν l x)‖ ≤
      D * |weight ν a f x * spinMoment ν m x|
    rw [Real.norm_eq_abs, mul_left_comm d, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg ((Mesh.input_of_free hν).positive n m x), mul_left_comm D]
    by_cases hx : weight ν a f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
  have hm := (summable_term m f ν a).abs.hasSum.mul_left D
  have hs := Summable.of_norm_bounded hm.summable hg
  have ht : Summable (fun x => weight ν a f x * X x) := by
    simpa only [g, sub_add_cancel] using hs.add ((summable_term l f ν a).mul_left d)
  refine ⟨ht, ?_⟩
  rw [value, ← tsum_mul_left, ← ht.tsum_sub ((summable_term l f ν a).mul_left d),
    ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded hm hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate
