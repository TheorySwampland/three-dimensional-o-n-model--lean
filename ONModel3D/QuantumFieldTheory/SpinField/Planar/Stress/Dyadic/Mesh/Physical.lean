module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Restoring the physical cell intensity

The factor `n³` cancels the lattice volume in the local moments.
In the subtraction at two meshes the factor is restored at the larger
radius, exactly as in the comparison required by `TrueResponse`.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C K q : ℝ} {n r k : ℕ}

theorem projection_eq (U : Network) (h : ℕ → ℝ) (A : ℝ) (p : Part) (n : ℕ) :
    Response.projection (physical U h A) p n = (n : ℝ) ^ 3 • probe U h A p n := by
  funext σ
  exact contraction_smul_right _ _ _

theorem change_prediction (U : Network) (h : ℕ → ℝ) (A : ℝ) (p : Part)
    {n : ℕ} (hn : 0 < n) (m : ℕ) :
    prediction (Response.projection (physical U h A) p m - ((m : ℝ) / n) ^ 3 •
      Response.projection (physical U h A) p n) m =
      (m : ℝ) ^ 3 * prediction (probe U h A p m - probe U h A p n) m := by
  rw [projection_eq, projection_eq, smul_smul, div_pow, div_mul_cancel₀ _ (by positivity),
    ← smul_sub, prediction_smul, abs_of_nonneg (by positivity)]

theorem LocalBound.symmetry (hl : LocalBound ν U h A C K q) :
    ∀ᶠ n in atTop, CubicTensor (physical U h A n) ∧ ∀ σ, (physical U h A n σ).trace = 0 := by
  filter_upwards [hl] with n hn
  refine ⟨hn.cubic.smul _, fun σ => ?_⟩
  rw [physical, Matrix.trace_smul, hn.traceless, smul_zero]

theorem LocalBound.projection (hl : LocalBound ν U h A C K q) (p : Part) :
    ∀ᶠ n in atTop, IntegrableProbe p (Response.projection (physical U h A) p n) ∧
      DependsOn (Response.projection (physical U h A) p n)
        (box (reportRadius h C A n) : Set Site) := by
  filter_upwards [hl] with n hn
  rw [projection_eq]
  exact ⟨(hn.probe_integrable p).smul _, fun _ _ he => congrArg (((n : ℝ) ^ 3) * ·) (hn.probe_support p he)⟩

private theorem scale_volume {n : ℕ} (hn : 0 < n)
    (hlog : 0 ≤ log (1 / h n)) :
    (n : ℝ) ^ 3 * (K * (length h n)⁻¹ ^ 3 * depth A (h n) ^ q) =
      K * (h n)⁻¹ ^ 3 * (1 + log (1 / h n)) ^ (A * q) := by
  rw [depth, Real.rpow_mul (by positivity), length, mul_inv]
  have ht : (n : ℝ) ^ 3 * (n : ℝ)⁻¹ ^ 3 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by positivity), one_pow]
  rw [mul_pow]
  linear_combination K * (h n)⁻¹ ^ 3 * ((1 + log (1 / h n)) ^ A) ^ q * ht

theorem LocalBound.cellMoment (hl : LocalBound ν U h A C K q)
    {a δ : ℝ} (hh : ReportScaleBound h a δ) (hK : 0 < K) (hA : 0 ≤ A) (hq : 0 ≤ q) :
    CellMoment ν h (physical U h A) := by
  refine ⟨K, A * q, hK, mul_nonneg hA hq, ?_⟩
  filter_upwards [hl, hh.tendsto_log.eventually_ge_atTop 0,
      eventually_gt_atTop 0] with n hn hlog hn' i j
  obtain ⟨hi, he⟩ := hn.state i j
  refine ⟨hi.const_mul ((n : ℝ) ^ 3), ?_⟩
  simp only [physical, Matrix.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (scale_volume hn' hlog)

theorem LocalBound.initial (hl : LocalBound ν U h A C K q)
    {a δ : ℝ} (hh : ReportScaleBound h a δ) (hC : 0 < C) (hK : 0 < K) (hA : 0 ≤ A)
    (ht : Tendsto (fun n : ℕ => n * h n) atTop atTop) (p : Part) :
    ∃ F b : ℝ, 0 < F ∧ ∀ᶠ n : ℕ in atTop,
      h n ^ 3 * prediction (Response.projection (physical U h A) p n) (reportRadius h C A n) ≤
        F * (1 + log (1 / h n)) ^ b := by
  refine ⟨2 * K, A * q, by positivity, ?_⟩
  filter_upwards [hl, hh.positive, eventually_gt_atTop 0,
      (hh.tendsto_radius hC hA ht).eventually_gt_atTop 0, hh.tendsto_log.eventually_ge_atTop 0]
    with n hn hp hn' hr hlog
  rw [projection_eq, prediction_smul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hn.probe_prediction p le_rfl hr) (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_left_comm ((n : ℝ) ^ 3) 2, scale_volume hn' hlog]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
