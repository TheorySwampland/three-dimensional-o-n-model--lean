module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Block
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The cost of joining the two signs of all planes inside a layer,
continuity/smooth-charge.md, lines 83–123. A part of the convexity is spent
on the gradient of the real rotation, so only its square enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace NNReal

variable {N : ℕ+} {B E : Type*} [Fintype B] [Fintype E]

/-- The interaction inside a layer. -/
def bondPotential (N : ℕ+) (β : ℝ) (u v : E → B) : C(B → Spin N, ℝ) :=
  ⟨fun s => β * ∑ e, ⟪(s (u e)).val, (s (v e)).val⟫_ℝ, by fun_prop⟩

omit [Fintype B] in
theorem bondPotential_apply (β : ℝ) (u v : E → B) (s : B → Spin N) :
    bondPotential N β u v s = β * ∑ e, ⟪(s (u e)).val, (s (v e)).val⟫_ℝ := rfl

omit [Fintype B] in
theorem bondPotential_invariant (β : ℝ) (u v : E → B) : Invariant (bondPotential N β u v) := by
  intro U s
  simp only [bondPotential_apply, rotateLayer_apply, U.inner_map_map]

omit [Fintype B] in
theorem bondPotential_mem (p : Pairing N) {β : ℝ} (hβ : 0 ≤ β) (u v : E → B) :
    Pairing.complexPotential (bondPotential N β u v) ∈ cone (p.generator (B := B)) := by
  have he : Pairing.complexPotential (bondPotential N β u v) =
      (β : ℂ) • ∑ e, ∑ c, (p.weight 0 c : ℂ) •
        (p.generator (B := B) (u e, p.swap c) * p.generator (v e, c)) := by
    ext s
    change ((β * ∑ e, ⟪(s (u e)).val, (s (v e)).val⟫_ℝ : ℝ) : ℂ) = _
    rw [ContinuousMap.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum,
      ContinuousMap.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ContinuousMap.sum_apply, ← p.turn.link_zero, ← Complex.ofReal_zero, p.link_eq_sum]
    rfl
  rw [he]
  exact smul_mem_cone ((cone _).sum_mem fun e _ => (cone _).sum_mem fun c _ =>
    smul_mem_cone ((cone _).mul_mem (mem_cone _ _) (mem_cone _ _)) (p.weight_nonneg _ _)) hβ

theorem abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ 2 * x^2 := by
  have h (y : ℝ) (hy : 0 ≤ y) : |Real.sin y - y| ≤ 2 * y^2 := by
    have h1 : Real.sin y ≤ y := Real.sin_le hy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]
    rcases le_total y 1 with h2 | h2
    · rcases hy.eq_or_lt with h3 | h3
      · rw [← h3]
        simp
      · have h4 := Real.sin_gt_sub_cube h3
        nlinarith only [h4, mul_nonneg hy (mul_nonneg hy (sub_nonneg.mpr h2)), mul_nonneg hy hy]
    · have h4 := Real.neg_one_le_sin y
      nlinarith only [h4, h2]
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · have := h (-x) (neg_nonneg.mpr hx)
    rw [Real.sin_neg, ← neg_sub', abs_neg, neg_sq] at this
    exact this

theorem one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x^2 / 2 := by
  linarith only [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem Turn.norm_op_le (T : Turn N) (x : SpinSpace N) : ‖T.op x‖ ≤ ‖x‖ := by
  have h : ‖x + T.op (T.op x)‖^2 = ‖x‖^2 - ‖T.op x‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, T.inner_square_square, T.skew, T.skew]
    ring
  have h2 := sq_nonneg ‖x + T.op (T.op x)‖
  rw [h] at h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp h2)

/-- Linear interpolation of a small rotation agrees with a full one up to the
square of the angle. -/
theorem rotate_gap (T : Turn N) (x y : Spin N) (δ : ℝ) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ⟪x.val, y.val⟫_ℝ + (⟪x.val, T.rotate δ y.val⟫_ℝ - ⟪x.val, y.val⟫_ℝ) / b ≤
      ⟪x.val, T.rotate (δ / b) y.val⟫_ℝ + 5 * (δ / b)^2 := by
  have hx : ‖x.val‖ = 1 := norm_eq_of_mem_sphere x
  have hy : ‖y.val‖ = 1 := norm_eq_of_mem_sphere y
  let A := ⟪T.op x.val, T.op y.val⟫_ℝ
  let D := ⟪x.val, T.op y.val⟫_ℝ
  have hA : |A| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul ((T.norm_op_le _).trans_eq hx) ((T.norm_op_le _).trans_eq hy) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1))
  have hD : |D| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hx.le ((T.norm_op_le _).trans_eq hy) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  rw [T.inner_rotate_right, T.inner_rotate_right]
  change _ + (_ - (1 - Real.cos δ) * A + Real.sin δ * D - _) / b ≤
    _ - (1 - Real.cos (δ / b)) * A + Real.sin (δ / b) * D + _
  let w := δ / b
  have hw : δ = b * w := (mul_div_cancel₀ δ hb.ne').symm
  have h1 : |(1 - Real.cos δ) / b| ≤ w^2 / 2 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) hb.le), div_le_iff₀ hb]
    refine (one_sub_cos_le δ).trans ?_
    rw [hw]
    nlinarith only [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hb1)) (sq_nonneg w)]
  have h2 : |1 - Real.cos w| ≤ w^2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    exact one_sub_cos_le w
  have h3 : |Real.sin δ / b - w| ≤ 2 * w^2 := by
    have h := abs_sin_sub_le δ
    have he : Real.sin δ / b - w = (Real.sin δ - δ) / b := by
      unfold w
      ring
    rw [he, abs_div, abs_of_pos hb, div_le_iff₀ hb]
    refine h.trans ?_
    rw [hw]
    nlinarith only [mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hb1)) (sq_nonneg w)]
  have h4 := abs_sin_sub_le w
  have q1 : -((1 - Real.cos δ) / b * A) ≤ w^2 / 2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h1 hA (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have q2 : (1 - Real.cos w) * A ≤ w^2 / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h2 hA (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have q3 : (Real.sin δ / b - w) * D ≤ 2 * w^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h3 hD (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have q4 : -((Real.sin w - w) * D) ≤ 2 * w^2 := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul h4 hD (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have he : (⟪x.val, y.val⟫_ℝ - (1 - Real.cos δ) * A + Real.sin δ * D - ⟪x.val, y.val⟫_ℝ) / b =
      -((1 - Real.cos δ) / b * A) + Real.sin δ / b * D := by ring
  rw [he]
  change _ ≤ _ - (1 - Real.cos w) * A + Real.sin w * D + 5 * w^2
  linarith only [q1, q2, q3, q4]

variable {β : ℝ}

omit [Fintype B] in
/-- The potential after a rotation which depends on the site. -/
theorem turnPotential_bond (T : Turn N) (β : ℝ) (u v : E → B) (φ : B → ℝ) (s : B → Spin N) :
    turnPotential (fun x => T.rotation (φ x)) (bondPotential N β u v) s =
      β * ∑ e, ⟪(s (u e)).val, T.rotate (φ (v e) - φ (u e)) (s (v e)).val⟫_ℝ := by
  change β * ∑ e, ⟪T.rotate (φ (u e)) (s (u e)).val, T.rotate (φ (v e)) (s (v e)).val⟫_ℝ = _
  simp only [T.inner_rotate_rotate]

theorem level_mix_le (hβ : 0 ≤ β) (P : Pair N) (u v : E → B) (φ : B → ℝ) (η : ℝ) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) :
    level β (fun x => P.mix (φ x)) (fun _ => (1 - b) * η) (bondPotential N β u v) ≤
      (level β (fun _ => P.first) (fun _ => η) (bondPotential N β u v))^(1 - b) *
        (Real.exp (β * ∑ e, 5 * ((φ (v e) - φ (u e)) / (2 * b))^2) *
          level β (fun _ => P.first) 0 (bondPotential N β u v))^b := by
  let W := bondPotential N β u v
  let WR := turnPotential (fun x => P.axis.rotation (φ x / 2)) W
  let WS := turnPotential (fun x => P.axis.rotation (φ x / 2 / b)) W
  rw [level_mix]
  have hc := level_convex hβ (fun _ : B => P.first) (fun _ => η) (fun _ => -η) W (b⁻¹ • (WR - W))
    hb.le hb1
  have h1 : W + b • (b⁻¹ • (WR - W)) = WR := by
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul, add_sub_cancel]
  have h2 : (fun _ : B => η + b * -η) = fun _ => (1 - b) * η := by
    funext x
    ring
  have h3 : (fun _ : B => η + -η) = (0 : B → ℝ) := by
    funext x
    exact add_neg_cancel η
  rw [h1, h2, h3] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (level_nonneg _ _ _ _) ?_ hb.le)
    (Real.rpow_nonneg (level_nonneg _ _ _ _) _))
  rw [← level_zero_turn β (fun _ : B => P.first) (fun x => P.axis.rotation (φ x / 2 / b)) W]
  refine level_potential_le _ _ fun s => ?_
  change W s + b⁻¹ * (WR s - W s) ≤ WS s + β * ∑ e, 5 * ((φ (v e) - φ (u e)) / (2 * b))^2
  unfold WR WS W
  rw [turnPotential_bond, turnPotential_bond, bondPotential_apply, ← mul_sub, ← mul_add,
    mul_left_comm b⁻¹, ← mul_add, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) hβ
  have h := rotate_gap P.axis (s (u e)) (s (v e)) (φ (v e) / 2 - φ (u e) / 2) hb hb1
  have e1 : (φ (v e) / 2 - φ (u e) / 2) / b = φ (v e) / 2 / b - φ (u e) / 2 / b := by ring
  have e2 : (φ (v e) - φ (u e)) / (2 * b) = φ (v e) / 2 / b - φ (u e) / 2 / b := by
    field_simp
  rw [e2, ← e1, inv_mul_eq_div]
  rw [e1] at h ⊢
  exact h

/-- The reduced table is bounded by a constant table and the gradient of its
profile. -/
theorem level_reduced_bound (hβ : 0 ≤ β) (P : Pair N) (u v : E → B) (φ : B → ℝ) (η : ℝ) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) :
    level β (fun _ => P.first) (fun x => Pair.reduced ((1 - b) * η) (φ x)) (bondPotential N β u v) ≤
      (level β (fun _ => P.first) (fun _ => η) (bondPotential N β u v))^(1 - b) *
        (Real.exp (β * ∑ e, 5 * ((φ (v e) - φ (u e)) / (2 * b))^2) *
          level β (fun _ => P.first) 0 (bondPotential N β u v))^b := by
  refine P.level_reduced_le hβ (fun _ => (1 - b) * η) φ _ (mul_nonneg
    (Real.rpow_nonneg (level_nonneg _ _ _ _) _) (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le
      (level_nonneg _ _ _ _)) _)) (level_mix_le hβ P u v φ η hb hb1) ?_
  have h := level_mix_le hβ P u v (fun x => -φ x) η hb hb1
  have he (e : E) : ((-φ (v e) - -φ (u e)) / (2 * b))^2 = ((φ (v e) - φ (u e)) / (2 * b))^2 := by ring
  simp only [he] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
