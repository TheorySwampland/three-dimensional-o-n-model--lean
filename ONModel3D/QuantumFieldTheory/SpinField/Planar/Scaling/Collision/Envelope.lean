module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Iterating the unit ratio bounds the normalized two-point function
uniformly down to pairs in a common cell. The iteration stops at a fixed
physical separation or when the spacing leaves the fine range. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter QFTInfra.Foundation
open scoped Topology

/-- Both offsets in a half-open cell lie in the same interval of
length a, so their difference costs at most one cell width. -/
theorem cell_gap (a : Spacing) (x y : Point 2) :
    ‖x - y‖ ≤ a.val * (‖cell a x - cell a y‖ + 1) := by
  have ha : 0 < a.val := a.property
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hc := norm_le_pi_norm (cell a x - cell a y) i
  rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub, abs_le] at hc
  have hr (v : Point 2) :
      0 ≤ v i - (cell a v i : ℝ) * a.val ∧ v i - (cell a v i : ℝ) * a.val < a.val :=
    ⟨Int.sub_floor_div_mul_nonneg _ ha, Int.sub_floor_div_mul_lt _ ha⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [(hr x).1, (hr y).2, mul_le_mul_of_nonneg_right hc.1 ha.le]
  · linarith only [(hr x).2, (hr y).1, mul_le_mul_of_nonneg_right hc.2 ha.le]

variable {ν : State} {z : UnitFn} {Δ p : ℝ}

/-- The ratio at the one fixed dilation by two bounds every fine step,
with an arbitrarily small loss in the exponent. -/
private theorem unit_step (h : Regular ν z Δ) (hp : 2 * Δ < p) :
    ∀ᶠ a in (atBot : Filter Spacing),
      (z a).val ^ 2 ≤ (2 : ℝ) ^ p * (z (Dilation.mesh ⟨2, two_pos⟩ a)).val ^ 2 := by
  have hcut : (2 : ℝ) ^ (-p) < ((2 : ℝ) ^ (-Δ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast zero_le_two, Nat.cast_two]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith only [hp])
  filter_upwards [((h.ratio ⟨2, two_pos⟩).pow 2).eventually_const_lt hcut] with a ha
  rw [Real.rpow_neg zero_le_two, div_pow] at ha
  have hi := (le_div_iff₀ (sq_pos_of_pos (z a).property)).mp ha.le
  rw [← div_eq_inv_mul] at hi
  exact (div_le_iff₀' (by positivity)).mp hi

/-- Keep doubling while both the spacing and the physical separation
are small. The power in the bound cancels the loss at every step. -/
private theorem iterate {d : Spacing} {C R : ℝ} (hC : 0 < C) (hR : 0 < R) (hp : 0 < p)
    (u : Spacing → ℝ)
    (hstep : ∀ a ≤ d, u a ≤ (2 : ℝ) ^ p * u (Dilation.mesh ⟨2, two_pos⟩ a))
    (hstop : ∀ a ≤ d, d.val ≤ 2 * a.val ∨ 1 ≤ 2 * (a.val * R) → u a ≤ C)
    (a : Spacing) (ha : a ≤ d) :
    u a ≤ C * (1 + (a.val * R) ^ (-p)) := by
  have hpos : 0 < a.val * R := mul_pos a.property hR
  rcases le_total 1 (a.val * R) with ht | ht
  · exact (hstop a ha (.inr (by linarith only [ht]))).trans
      (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (by positivity)))
  refine le_trans (b := C * (a.val * R) ^ (-p)) ?_
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hC.le)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d.val / a.val) (one_lt_two (α := ℝ))
  replace hn := (div_lt_iff₀ a.property).mp hn
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (not_lt.mpr ha hn).elim
  | succ n ih =>
    by_cases hs : d.val ≤ 2 * a.val ∨ 1 ≤ 2 * (a.val * R)
    · exact (hstop a ha hs).trans (le_mul_of_one_le_right hC.le
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos ht (neg_nonpos.mpr hp.le)))
    push Not at hs
    let b := Dilation.mesh ⟨2, two_pos⟩ a
    have hb : b.val = 2 * a.val := rfl
    have hbR : b.val * R = 2 * (a.val * R) := by rw [hb, mul_assoc]
    have hbr : b.val * R ≤ 1 := hbR.trans_le hs.2.le
    have hbn : d.val < (2 : ℝ) ^ n * b.val := by rwa [hb, ← mul_assoc, ← pow_succ]
    have hnext := ih b hs.1.le (mul_pos b.property hR) hbr hbn
    refine (hstep a ha).trans ((mul_le_mul_of_nonneg_left hnext (by positivity)).trans_eq ?_)
    rw [hbR, Real.mul_rpow zero_le_two hpos.le, Real.rpow_neg zero_le_two,
      mul_left_comm, ← mul_assoc ((2 : ℝ) ^ p), mul_inv_cancel₀ (by positivity), one_mul]

/-- At physical distance bounded away from zero, the pointwise
susceptibility estimate applies directly. Near the largest allowed
spacing, the unit is bounded by the same comparison at the origin. -/
private theorem stop_bound (h : Regular ν z Δ) {C : ℝ} (hC : 0 < C) {a d : Spacing}
    (ha : a.val ≤ 1 / 4) (hb : (z a).val ^ 2 * Threshold.boxDensity ν (meshRadius a) ≤ C)
    (x : Site) (hs : d.val ≤ 2 * a.val ∨ 1 ≤ 2 * (a.val * (‖x‖ + 1))) :
    (z a).val ^ 2 * twoPoint ν x ≤
      max (C * (2 / d.val) ^ 3) (Threshold.Window.pointFactor * C) := by
  have hm := meshRadius_mul_le_one (a := a) (ha.trans (by norm_num))
  rcases hs with hs | hs
  · refine le_trans ?_ (le_max_left _ _)
    have hx : twoPoint ν x ≤ 1 := (le_abs_self _).trans
      (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν x)
    have hr : 0 < (meshRadius a : ℝ) := Nat.cast_pos.mpr (meshRadius_pos a)
    have hd : (meshRadius a : ℝ) ≤ 2 / d.val := by
      rw [le_div_iff₀ d.property]
      linarith only [mul_le_mul_of_nonneg_left hs hr.le, hm]
    calc
      _ ≤ (z a).val ^ 2 * boxSum ν (meshRadius a) := mul_le_mul_of_nonneg_left
          (hx.trans (Threshold.one_le_boxSum h.free _)) (sq_nonneg _)
      _ ≤ C * (meshRadius a : ℝ) ^ 3 := (div_le_iff₀ (pow_pos hr 3)).mp (by
        rwa [mul_div_assoc])
      _ ≤ C * (2 / d.val) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 3) hC.le
  · refine le_trans ?_ (le_max_right _ _)
    have hx : (meshRadius a : ℝ) / 8 ≤ ‖x‖ := by
      apply le_of_mul_le_mul_right _ a.property
      linarith only [hm, ha, hs]
    refine (mul_le_mul_of_nonneg_left (Threshold.Window.shell_point h.free (meshRadius_pos a) hx)
      (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb Threshold.Window.pointFactor_pos.le

/-- The extra lattice step in the distance makes the estimate valid
even for the zero displacement. -/
theorem Regular.lattice_bound (h : Regular ν z Δ) (hp : 2 * Δ < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ x : Site,
      (z a).val ^ 2 * twoPoint ν x ≤ C * (1 + (a.val * (‖x‖ + 1)) ^ (-p)) := by
  obtain ⟨C, hC, hb⟩ := h.bound
  obtain ⟨d, hd⟩ := eventually_atBot.mp
    ((hb.and (unit_step h hp)).and (eventually_le_atBot (⟨1 / 4, by norm_num⟩ : Spacing)))
  let K := max (C * (2 / d.val) ^ 3) (Threshold.Window.pointFactor * C)
  have hK : 0 < K := (mul_pos Threshold.Window.pointFactor_pos hC).trans_le (le_max_right _ _)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_le_atBot d] with a ha x
  refine iterate hK (show 0 < ‖x‖ + 1 by positivity)
    (show 0 < p by linarith only [h.lower, hp]) (fun b => (z b).val ^ 2 * twoPoint ν x)
    ?_ ?_ a ha
  · intro b hb'
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hd b hb').1.2 (Threshold.twoPoint_nonneg h.free x)
  · exact fun b hb' => stop_bound h hC (hd b hb').2 (hd b hb').1.1 x

/-- The same majorant applies to the piecewise constant kernel, including
distinct physical points that belong to a single lattice cell. -/
theorem Regular.dominated (h : Regular ν z Δ) (hp : 2 * Δ < p) : Dominated ν z p := by
  obtain ⟨C, hC, hl⟩ := h.lattice_bound hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hl] with a ha x y hxy
  have hg : 0 ≤ grid ν z a x y :=
    mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg h.free _)
  rw [abs_of_nonneg hg]
  exact (ha (cell a x - cell a y)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (norm_sub_pos_iff.mpr hxy)
      (cell_gap a x y) (by linarith only [h.lower, hp]))) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
