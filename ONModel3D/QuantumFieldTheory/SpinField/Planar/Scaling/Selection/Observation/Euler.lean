module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Kernel

/-! Euler's equation on separated configurations is a pointwise
criterion for stationarity, with the dimension read from the variance
normalization. The proof uses analytic regularity away from collisions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical Critical.Interaction NonGaussian MeasureTheory QFTInfra.Foundation
open Equator.Magnetic (kernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {μ : FieldLaw 2} {n : ℕ} {x : Config 2 n}

private theorem separated_exp (hx : Function.Injective x) (t : ℝ) :
    Function.Injective (Real.exp t • x) :=
  fun _ _ h => hx (smul_right_injective (Point 2) (Real.exp_pos t).ne' h)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)

include hν hS hp hμ

theorem hasDerivAt_kernel (l : Fin n → Fin 2) (hx : Function.Injective x) (t : ℝ) :
    HasDerivAt (fun u => kernel μ n l (Real.exp u • x))
      (fderiv ℝ (kernel μ n l) (Real.exp t • x) (Real.exp t • x)) t := by
  obtain ⟨_, _, _, _, ha⟩ := Equator.Magnetic.reconstructs hν hS hp hμ
  exact (ha n l _ (separated_exp hx t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((Real.hasDerivAt_exp t).smul_const x)

theorem scales_iff_euler :
    (∃ Δ : ℝ, Scales μ Δ) ↔
      ∀ (k : ℕ) (l : Fin k → Fin 2) (y : Config 2 k), Function.Injective y →
        fderiv ℝ (kernel μ k l) y y = k * rate μ p * kernel μ k l y := by
  rw [scales_iff_kernel hν hS hp hμ]
  constructor
  · intro h k l y hy
    have he (u : ℝ) : kernel μ k l (Real.exp u • y) =
        Real.exp (u * (k * rate μ p)) * kernel μ k l y := by
      have hu := h k l y hy ⟨Real.exp u, Real.exp_pos u⟩
      simpa only [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] using hu
    have hd := hasDerivAt_kernel hν hS hp hμ l hy 0
    simp only [he, Real.exp_zero, one_smul] at hd
    simpa only [zero_mul, Real.exp_zero, one_mul] using!
      hd.unique ((((hasDerivAt_id' (0 : ℝ)).mul_const _).exp).mul_const _)
  · intro h k l y hy r
    let c := (k : ℝ) * rate μ p
    let F (u : ℝ) := kernel μ k l (Real.exp u • y)
    have hd (t : ℝ) : HasDerivAt F (c * F t) t := by
      have H := hasDerivAt_kernel hν hS hp hμ l hy t
      rw [h _ _ _ (separated_exp hy t)] at H
      exact H
    have hz (t : ℝ) : HasDerivAt (fun u => Real.exp (u * -c) * F u) 0 t := by
      refine ((((hasDerivAt_id' t).mul_const (-c)).exp).fun_mul (hd t)).congr_deriv ?_
      ring
    have he := is_const_of_deriv_eq_zero (fun t => (hz t).differentiableAt)
      (fun t => (hz t).deriv) 0 (Real.log r.val)
    simp only [F, zero_mul, Real.exp_zero, one_smul, one_mul, Real.exp_log r.property] at he
    change kernel μ k l (r.val • y) = r.val ^ c * _
    rw [he, Real.rpow_def_of_pos r.property, ← mul_assoc, ← Real.exp_add, mul_neg,
      add_neg_cancel, Real.exp_zero, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
