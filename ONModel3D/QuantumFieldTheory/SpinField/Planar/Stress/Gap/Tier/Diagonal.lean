module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Heat

/-! # The face diagonal in the first two Gaussian moments

A half turn about one coordinate changes only the sign of the cross
term in the square of the face coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

variable {a b : Space} {q r : ℝ} {g : Space → ℝ}

theorem inner_turn_self (ha : ‖a‖ = 1) (x : Space) :
    ⟪a, turn a x⟫_ℝ = ⟪a,x⟫_ℝ := by
  rw [turn_formula ha]
  simp [inner_sub_right, inner_add_right, real_inner_smul_right, ha]

theorem inner_turn_orthogonal (ha : ‖a‖ = 1) (hb : ⟪b,a⟫_ℝ = 0) (x : Space) :
    ⟪b, turn a x⟫_ℝ = -⟪b,x⟫_ℝ := by
  rw [turn_formula ha]
  simp [inner_sub_right, inner_add_right, real_inner_smul_right, hb]

theorem moment_turn (h : Slice q a g) (hr : 0 < r) {n : ℕ} (hn : 2*q < 3+n) :
    2 * moment r n face g =
      ∫ x, heat r x * (⟪face,x⟫_ℝ^n + ⟪face,turn a x⟫_ℝ^n) * g x := by
  let v (x : Space) := heat r x * ⟪face,x⟫_ℝ^n * g x
  have hv : Integrable v := h.moment_integrable hr hn face_unit
  have hw : Integrable (v ∘ turn a) :=
    ((turn a).measurePreserving.integrable_comp_emb
      (turn a).toMeasurableEquiv.measurableEmbedding).mpr hv
  change 2 * (∫ x, v x) = _
  rw [two_mul]
  have he : ∫ x, (v ∘ turn a) x = ∫ x, v x :=
    (turn a).measurePreserving.integral_comp (turn a).toMeasurableEquiv.measurableEmbedding v
  conv_lhs => rhs; rw [← he]
  rw [← integral_add hv hw]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hh : heat r (turn a x) = heat r x := by simp [heat]
  simp only [Function.comp_apply, v, hh, h.even]
  ring

theorem Slice.face_square (h : Slice q (basis 0) g) (hr : 0 < r) (hn : 2*q < 5) :
    2 * moment r 2 face g = moment r 2 (basis 0) g + moment r 2 (basis 1) g := by
  have hn' : 2*q < 3 + (↑(2:ℕ) : ℝ) := by norm_num; linarith
  rw [moment_turn h hr hn', moment, moment, ← integral_add
    (h.moment_integrable hr hn' (basis_unit 0)) (h.moment_integrable hr hn' (basis_unit 1))]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hb : ⟪basis 1, basis 0⟫_ℝ = 0 := by norm_num [basis_inner]
  simp only [face, real_inner_smul_left, inner_add_left, inner_turn_self h.unit,
    inner_turn_orthogonal h.unit hb, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem Slice.face_linear (h : Slice q a g) (hr : 0 < r) (hn : 2*q < 4)
    (hb : ⟪b,a⟫_ℝ = 0) (he : face = (Real.sqrt 2)⁻¹ • (a+b)) :
    moment r 1 face g = (Real.sqrt 2)⁻¹ * moment r 1 a g := by
  have hn' : 2*q < 3 + (↑(1:ℕ) : ℝ) := by norm_num; linarith
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [moment_turn h hr hn', moment, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rw [he]
  simp only [real_inner_smul_left, inner_add_left, inner_turn_self h.unit,
    inner_turn_orthogonal h.unit hb, pow_one]
  ring

theorem moment_neg (r : ℝ) (n : ℕ) (a : Space) (g : Space → ℝ) :
    moment r n a (-g) = -moment r n a g := by simp [moment, integral_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
