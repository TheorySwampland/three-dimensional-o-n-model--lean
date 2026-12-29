module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Total

/-! # Fixed-row matrix coefficients with heat between two readings -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy Ultra Recover
open Light.Plane
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

attribute [local irreducible] Light.Plane.restrict

variable {ν : ProbabilityMeasure Config} {W : Ultrafilter (ℕ × ℕ)} {i : ℕ}

theorem rowWeak_dagger (X : operators Wave.Layer) :
    rowWeak ν W i (dagger X) = star (rowWeak ν W i X) := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have h : Tendsto (fun q : ℕ × ℕ =>
      ⟪X.val (i, q) (restrict ν (i, q) x), restrict ν (i, q) y⟫_ℂ) W
      (𝓝 ⟪rowWeak ν W i X x, y⟫_ℂ) := by
    rw [← inner_conj_symm (rowWeak ν W i X x) y]
    exact (rowWeak_inner ν W i X y x).star.congr fun q => inner_conj_symm _ _
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  refine tendsto_nhds_unique (rowWeak_inner ν W i (dagger X) x y) (h.congr fun q => ?_)
  change _ = ⟪restrict ν (i, q) x, star (X.val (i, q)) (restrict ν (i, q) y)⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem tested_limit
    (Z : ∀ q : ℕ × ℕ, Wave.Layer (i, q) →L[ℂ] Wave.Layer (i, q))
    {C : ℝ} (hZ : ∀ q, ‖Z q‖ ≤ C) (x y : Whole ν)
    {a b : ∀ q : ℕ × ℕ, Wave.Layer (i, q)}
    (ha : Tendsto (fun q => ‖a q - restrict ν (i, q) x‖) W (𝓝 0))
    (hb : Tendsto (fun q => ‖b q - restrict ν (i, q) y‖) W (𝓝 0))
    {c : ℂ} (hc : Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, Z q (restrict ν (i, q) y)⟫_ℂ) W (𝓝 c)) :
    Tendsto (fun q => ⟪a q, Z q (b q)⟫_ℂ) W (𝓝 c) := by
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  let error (q : ℕ × ℕ) := ⟪a q, Z q (b q)⟫_ℂ - ⟪R q x, Z q (R q y)⟫_ℂ
  let bound (q : ℕ × ℕ) := ‖a q - R q x‖ * (C * (‖y‖ + 1)) + ‖x‖ * (C * ‖b q - R q y‖)
  have hC : 0 ≤ C := (norm_nonneg (Z (0, 0))).trans (hZ (0, 0))
  have hR (q : ℕ × ℕ) (v : Whole ν) : ‖R q v‖ ≤ ‖v‖ :=
    ((R q).le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound ν (i, q)))
  have hZ' (q : ℕ × ℕ) (v : Wave.Layer (i, q)) : ‖Z q v‖ ≤ C * ‖v‖ :=
    ((Z q).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hZ q) (norm_nonneg _))
  have hd : Tendsto bound W (𝓝 0) := by
    simpa only [bound, zero_mul, mul_zero, add_zero] using
      (ha.mul_const (C * (‖y‖ + 1))).add ((hb.const_mul C).const_mul ‖x‖)
  have herr : Tendsto error W (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd
    filter_upwards [hb.eventually_le_const zero_lt_one] with q hq
    have hy : ‖b q‖ ≤ ‖y‖ + 1 := by
      calc
        _ = ‖(b q - R q y) + R q y‖ := by rw [sub_add_cancel]
        _ ≤ ‖b q - R q y‖ + ‖R q y‖ := norm_add_le _ _
        _ ≤ 1 + ‖y‖ := add_le_add hq (hR q y)
        _ = _ := add_comm ..
    have hsplit : error q =
        ⟪a q - R q x, Z q (b q)⟫_ℂ + ⟪R q x, Z q (b q - R q y)⟫_ℂ := by
      simp only [error, inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((hZ' q _).trans (mul_le_mul_of_nonneg_left hy hC)) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hR q x) (hZ' q _) (norm_nonneg _) (norm_nonneg _))
  have ht := herr.add hc
  rw [zero_add] at ht
  refine ht.congr fun q => ?_
  change error q + ⟪R q x, Z q (R q y)⟫_ℂ = ⟪a q, Z q (b q)⟫_ℂ
  exact sub_add_cancel _ _

private theorem pow_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (n : ℕ) (x y : H) :
    ⟪x, (A ^ n) y⟫_ℂ = ⟪(A ^ n) x, y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left (A ^ n) y x, ← ContinuousLinearMap.star_eq_adjoint,
    star_pow, show star A = A from hA]

private theorem move_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A X Y : H →L[ℂ] H) (hA : IsSelfAdjoint A) (a b l : ℕ) (x y : H) :
    ⟪x, (A ^ a * X * A ^ l * Y * A ^ b) y⟫_ℂ =
      ⟪(A ^ l) (star X ((A ^ a) x)), Y ((A ^ b) y)⟫_ℂ := by
  simp only [mul_apply_eq_comp]
  rw [pow_inner A hA a, ← ContinuousLinearMap.adjoint_inner_left X,
    ← ContinuousLinearMap.star_eq_adjoint X, pow_inner A hA l]

private theorem move_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A X Y : H →L[ℂ] H) (hA : IsSelfAdjoint A) (a b l : ℕ) (x y : H) :
    ⟪x, (A ^ a * Y * A ^ l * X * A ^ b) y⟫_ℂ =
      ⟪(A ^ a) x, Y ((A ^ l) (X ((A ^ b) y)))⟫_ℂ := by
  simp only [mul_apply_eq_comp, pow_inner A hA a]

private theorem move_outer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A Z : H →L[ℂ] H) (hA : IsSelfAdjoint A) (a b : ℕ) (x y : H) :
    ⟪x, (A ^ a * Z * A ^ b) y⟫_ℂ = ⟪(A ^ a) x, Z ((A ^ b) y)⟫_ℂ := by
  simp only [mul_apply_eq_comp, pow_inner A hA a]

variable (hν : IsFreeBoundaryState betaChi ν)
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  {B : Finset Sweep.Site} {X : operators Wave.Layer}

include hW in
theorem forward_limit (hX : rowOn W X i B) (Y : operators Wave.Layer)
    (x y : Whole ν) (a b l : ℕ) (hl : 0 < l) :
    Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, (transfer (step hν) (i, q) ^ a * X.val (i, q) *
        transfer (step hν) (i, q) ^ l * Y.val (i, q) * transfer (step hν) (i, q) ^ b)
          (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, (step hν ^ a * rowWeak ν W i X * step hν ^ l * rowWeak ν W i Y * step hν ^ b) y⟫_ℂ) := by
  let A := step hν
  let T (q : ℕ × ℕ) := transfer A (i, q)
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  let x' := (A ^ l) (star (rowWeak ν W i X) ((A ^ a) x))
  let y' := (A ^ b) y
  let F (q : ℕ × ℕ) := (T q ^ l) (star (X.val (i, q)) ((T q ^ a) (R q x)))
  let G (q : ℕ × ℕ) := (T q ^ b) (R q y)
  have hF : Tendsto (fun q => ‖F q - R q x'‖) W (𝓝 0) := by
    have h := power_after_reading hν hW (rowOn_dagger hX) x a l hl
    rw [rowWeak_dagger] at h
    exact h
  have hG : Tendsto (fun q => ‖G q - R q y'‖) W (𝓝 0) := transfer_power_row hν hW i y b
  have hA := (step_positive hν).isSelfAdjoint
  rw [move_left A _ _ hA a b l]
  refine (tested_limit (fun q => Y.val (i, q)) (fun q => Y.property.choose_spec (i, q))
    x' y' hF hG (rowWeak_inner ν W i Y x' y')).congr fun q => ?_
  exact (move_left (T q) _ _ (transfer_positive _ _ (step_positive hν)).isSelfAdjoint
    a b l (R q x) (R q y)).symm

include hW in
theorem reverse_limit (hX : rowOn W X i B) (Y : operators Wave.Layer)
    (x y : Whole ν) (a b l : ℕ) (hl : 0 < l) :
    Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, (transfer (step hν) (i, q) ^ a * Y.val (i, q) *
        transfer (step hν) (i, q) ^ l * X.val (i, q) * transfer (step hν) (i, q) ^ b)
          (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, (step hν ^ a * rowWeak ν W i Y * step hν ^ l * rowWeak ν W i X * step hν ^ b) y⟫_ℂ) := by
  let A := step hν
  let T (q : ℕ × ℕ) := transfer A (i, q)
  let R (q : ℕ × ℕ) := restrict ν (i, q)
  let x' := (A ^ a) x
  let y' := (A ^ l) (rowWeak ν W i X ((A ^ b) y))
  let F (q : ℕ × ℕ) := (T q ^ a) (R q x)
  let G (q : ℕ × ℕ) := (T q ^ l) (X.val (i, q) ((T q ^ b) (R q y)))
  have hF : Tendsto (fun q => ‖F q - R q x'‖) W (𝓝 0) := transfer_power_row hν hW i x a
  have hG : Tendsto (fun q => ‖G q - R q y'‖) W (𝓝 0) :=
    power_after_reading hν hW hX y b l hl
  rw [move_right A _ _ (step_positive hν).isSelfAdjoint a b l]
  refine (tested_limit (fun q => Y.val (i, q)) (fun q => Y.property.choose_spec (i, q))
    x' y' hF hG (rowWeak_inner ν W i Y x' y')).congr fun q => ?_
  exact (move_right (T q) _ _ (transfer_positive _ _ (step_positive hν)).isSelfAdjoint
    a b l (R q x) (R q y)).symm

include hW in
/-- Varying the two external heat powers preserves a fixed-row matrix limit. -/
theorem outer_limit
    (Z : ∀ q : ℕ × ℕ, Wave.Layer (i, q) →L[ℂ] Wave.Layer (i, q))
    {C : ℝ} (hZ : ∀ q, ‖Z q‖ ≤ C) (Z₀ : Whole ν →L[ℂ] Whole ν)
    (h : ∀ x y : Whole ν, Tendsto (fun q : ℕ × ℕ =>
      ⟪restrict ν (i, q) x, Z q (restrict ν (i, q) y)⟫_ℂ) W (𝓝 ⟪x, Z₀ y⟫_ℂ))
    (x y : Whole ν) (a b : ℕ) :
    Tendsto (fun q : ℕ × ℕ => ⟪restrict ν (i, q) x,
      (transfer (step hν) (i, q) ^ a * Z q * transfer (step hν) (i, q) ^ b)
        (restrict ν (i, q) y)⟫_ℂ) W
      (𝓝 ⟪x, (step hν ^ a * Z₀ * step hν ^ b) y⟫_ℂ) := by
  rw [move_outer _ _ (step_positive hν).isSelfAdjoint]
  refine (tested_limit Z hZ ((step hν ^ a) x) ((step hν ^ b) y)
    (transfer_power_row hν hW i x a) (transfer_power_row hν hW i y b) (h _ _)).congr fun q => ?_
  exact (move_outer _ _ (transfer_positive _ _ (step_positive hν)).isSelfAdjoint
    a b (restrict ν (i, q) x) (restrict ν (i, q) y)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Heat
end
