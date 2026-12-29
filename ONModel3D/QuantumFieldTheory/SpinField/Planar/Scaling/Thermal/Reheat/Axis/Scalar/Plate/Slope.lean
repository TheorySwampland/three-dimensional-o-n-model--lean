module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Physical
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-! The cut-line estimate on physical matrix elements bounds the
differentiated probe readings in the reflected Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} (B : Reflection Q) (j : Fin 3) {δ C : ℝ}
  {X : B.Space} {g : Probe → ℝ → ℂ} {d : Probe → ℂ}

theorem bounded_slope (hδ : 0 < δ) (hder : ∀ p, HasDerivAt (g p) (d p) 0)
    (he : ∀ p t, |t| < δ → g p t = ⟪X,
      Rotation.physical (B.mirrors.axis 0) (Rotation.cutLine 0 j δ t) (B.vector p)⟫_ℂ) :
    Bounded B.vector d (2 * ‖X‖ / δ) := by
  intro c
  let W := Finsupp.linearCombination ℂ B.vector c
  let G (t : ℝ) := Finsupp.linearCombination ℂ (fun p => g p t) c
  have hd : HasDerivAt G (Finsupp.linearCombination ℂ d c) 0 := by
    simp only [G, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
    exact HasDerivAt.fun_sum fun p _ => (hder p).const_mul (c p)
  have hread (t : ℝ) (ht : |t| < δ) : G t = ⟪X,
      Rotation.physical (B.mirrors.axis 0) (Rotation.cutLine 0 j δ t) W⟫_ℂ := by
    simp only [G, W, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      inner_sum, inner_smul_right, fun p => he p t ht, smul_eq_mul]
  refine le_of_tendsto hd.tendsto_slope_zero_right.norm ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have habs : |t| < δ := by
    rw [abs_of_pos ht.1]
    exact ht.2
  have hzero : G 0 = ⟪X, Rotation.physical (B.mirrors.axis 0) (Rotation.cutLine 0 j δ 0) W⟫_ℂ := by
    simpa only [Complex.ofReal_zero] using hread 0 (by simpa using hδ)
  have hb := Rotation.cutLine_norm (B.mirrors.axis 0) B.mirrors j habs X W
  rw [← hread t habs, ← hzero, abs_of_pos ht.1] at hb
  rw [zero_add, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht.1]
  calc
    _ ≤ t⁻¹ * ((2 * (‖X‖ * ‖W‖) / δ) * t) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr ht.1.le)
    _ = (2 * ‖X‖ / δ) * ‖W‖ := by
      rw [mul_comm (2 * (‖X‖ * ‖W‖) / δ) t, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
      ring

theorem bounded_slope_of_le (hδ : 0 < δ) (hX : ‖X‖ ≤ C)
    (hder : ∀ p, HasDerivAt (g p) (d p) 0)
    (he : ∀ p t, |t| < δ → g p t = ⟪X,
      Rotation.physical (B.mirrors.axis 0) (Rotation.cutLine 0 j δ t) (B.vector p)⟫_ℂ) :
    Bounded B.vector d (2*C/δ) := by
  intro c
  refine (bounded_slope B j hδ hder he c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX (by norm_num)) hδ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
