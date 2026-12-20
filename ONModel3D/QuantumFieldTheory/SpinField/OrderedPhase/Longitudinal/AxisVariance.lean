module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisMean
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SiteComparison
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Perturb

/-! The single-site upper bound in longitudinal-zero/proof.md (4), lines 35–39.
Use the comparison at one site with an unobserved record. Its constant
positive weight cancels, and centering at the mean minimizes the second moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open Critical.Charge (Residual)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {x y : Fin N}

theorem axisVariance_le (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hxy : x ≠ y) :
    variance (fun σ => axisValue x (σ 0)) ν.toMeasure ≤ axisMean ν (axisValue y ^ 2) := by
  obtain ⟨t, htx, hty, _⟩ := exists_unused_axis (by omega) x y x
  obtain ⟨i, j, hij, hx, ht, hy⟩ := exists_two_unused_axes hN x t y
  let u : Residual i j := ⟨x, hx⟩
  let v : Residual i j := ⟨t, ht⟩
  let z : Residual i j := ⟨y, hy⟩
  obtain ⟨a, ha⟩ := variance_sites_weighted (u := u) (v := v) (z := z)
    (c := 0) (d := 1) (p := 1/2) hij (by omega) hβ hν
    (fun e => htx.symm (congrArg Subtype.val e)) (fun e => hxy (congrArg Subtype.val e))
    (fun e => hty (congrArg Subtype.val e)) (by norm_num) zero_le_one
    (fun _ : Fin 1 => (0 : Site)) (fun _ _ _ => Subsingleton.elim _ _) isRecordResponse_base
    (fun _ => none) (by constructor <;> norm_num) (fun _ => 1)
  simp only [Sparse.recordWeight, Fin.prod_univ_one, Sparse.weight, Fin.sum_univ_one,
    one_mul, zero_mul, sub_zero, integral_const_mul] at ha
  have hX : Continuous (fun σ : SpinConfiguration N => axisValue x (σ 0)) :=
    (degree_axisValue x).isPolynomial.continuous.comp (continuous_apply 0)
  rw [← variance_sub_const hX.aestronglyMeasurable a]
  refine (variance_le_expectation_sq (hX.sub continuous_const).aestronglyMeasurable).trans ?_
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 - 1/2)).mp ha

theorem axisMoment_upper (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hxy : x ≠ y) :
    axisMean ν (axisValue x ^ 2 - axisValue y ^ 2) ≤ (spontaneousMagnetization N β)^2 := by
  have hx := (degree_axisValue x).isPolynomial.continuous
  have hy := (degree_axisValue y).isPolynomial.continuous
  have hX : MemLp (fun σ => axisValue x (σ 0)) 2 ν.toMeasure :=
    (hx.comp (continuous_apply 0)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := axisVariance_le hν hN hβ hxy
  rw [variance_eq_sub hX] at h
  rw [axisMean_sub ν (hx.pow 2) (hy.pow 2), ← axisMean_first hν]
  exact sub_le_comm.mp h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
